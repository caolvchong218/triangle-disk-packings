import TrianglePacking.CriticalFar

/-!
# Short arrows and both equality cases

The bottom head u and the top head t force special angles and tangent
lengths. All angles in the statements are in degrees.
-/
noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open Real
open TrianglePacking.Cycle (Normal Long Test)

variable {v w : Normal} {g : ℝ} {s : Bool}

/-- Saturation at the lower head depth fixes the tail's position. -/
private theorem base_data (hv : OnDisk v) (weak : H * v.p - v.x/2 ≤ w.x)
    (bottom : w.x = u) : v.x = 0 ∧ v.p = q := by
  have vx : v.x = 0 := by linarith only [weak, bottom, rise hv, v.nonneg]
  refine ⟨vx, mul_left_cancel₀ H_pos.ne' ?_⟩
  change H * v.p = u
  linarith only [weak, bottom, rise hv, vx]

/-- The secondary support at a tail of depth at least u cannot fit
unless the two depths are exactly u and t. -/
private theorem peak_data (hv : OnDisk v) (hw : OnDisk w) (hi : u ≤ v.x)
    (sep : v.x/2 + H * v.p ≤ w.x) :
    v.x = u ∧ v.p = pStar ∧ w.x = t ∧ w.p = 1/2 := by
  have lp : pStar ≤ v.p := by linarith only [hi, aboveU hv hi]
  have mul := mul_le_mul_of_nonneg_left lp H_pos.le
  have wx : w.x = t := by linarith only [depth hw, t_eq, hi, sep, mul]
  refine ⟨by linarith only [t_eq, hi, sep, mul, wx], ?_, wx, top hw wx⟩
  apply mul_left_cancel₀ H_pos.ne'
  linarith only [t_eq, hi, sep, mul, wx]

/-- Extend the secondary test to closed-disk contacts. The only way the
head can equal the separating support is zero angular deviation. -/
theorem by_secondary (hv : OnDisk v) (hw : OnDisk w) (lg : 0 ≤ g) (rg : g ≤ 120)
    (test : Secondary s v w g) : 48 < g ∧ Arrow s v w g := by
  let turn := if g ≤ 60 then s else !s
  have hi : |60 - g| ≤ 90 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := sin_floor (abs_nonneg _) hi
  have hp := pos hw
  have hr : 0 < reach w turn := hp.trans_le (reach_ge hw turn)
  have proj : v.x / 2 + H * v.p + reach w turn * sin (rad |60 - g|) ≤ w.x :=
    test.projection.trans (by simpa using mul_le_mul_of_nonneg_left (cos_le_one (rad |60 - g|)) w.nonneg)
  have hsep : v.x / 2 + H * v.p ≤ w.x := by
    have nn : 0 ≤ sin (rad |60 - g|) := by linarith only [hs, abs_nonneg (60-g)]
    linarith only [proj, mul_nonneg hr.le nn]
  have contact : v.x / 2 + H * v.p = w.x → g = 60 := by
    intro eq
    by_contra ne
    have ng : 60 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
    have sn : 0 < sin (rad |60 - g|) := by linarith only [hs, abs_pos.mpr ng]
    linarith only [proj, mul_pos hr sn, eq]
  obtain ⟨shallow, smallp⟩ := short hv v.p le_rfl (by linarith only [hsep, depth hw, v.nonneg])
  constructor
  · by_contra! small
    have sn := sin12.trans_le (sin_interval (by norm_num) hi
      (by rw [abs_of_nonneg (by linarith : 0 ≤ 60 - g)]; linarith))
    linarith only [proj, rise hv, v.nonneg, cauchy hw, mul_le_mul (reach_ge hw turn)
      sn.le (by norm_num) hr.le]
  · refine ⟨⟨test.orientation, by linarith only [smallp]⟩, by linarith only [shallow],
      by linarith only [hsep, rise hv, v.nonneg], ?_, ?_, ?_, ?_⟩
    · intro _
      by_contra! large
      exact large.ne (peak_data hv hw large.le hsep).1.symm
    · intro near side
      right
      have eq : turn = s := if_pos (by linarith : g ≤ 60)
      rw [eq] at proj hr
      have sn := sin2.trans_le (sin_interval (by norm_num) hi
        (by rw [abs_of_nonneg (by linarith : 0 ≤ 60 - g)]; linarith))
      have lt := mul_lt_mul_of_pos_left sn hr
      have le := mul_le_mul_of_nonneg_right (reach_long side).le (show (0:ℝ) ≤ 0.034 by norm_num)
      linarith only [proj, rise hv, v.nonneg, lt, le]
    · intro bottom
      obtain ⟨vx, vp⟩ := base_data hv (by linarith only [hsep, v.nonneg] :
        H * v.p - v.x/2 ≤ w.x) bottom
      exact ⟨vx, vp, Or.inl (contact (by rw [vx, vp, bottom]; unfold u; ring))⟩
    · intro _ hi
      obtain ⟨vx, vp, wx, wp⟩ := peak_data hv hw hi hsep
      exact ⟨vx, vp, wx, wp, contact (by rw [vx, vp, wx, ← t_eq])⟩

private theorem sin_mid (lg : 60 ≤ g) (rg : g ≤ 120) :
    H ≤ sin (rad g) ∧ -(1 / 2) ≤ cos (rad g) := by
  have hi := cos_interval (by norm_num) (by linarith) lg
  have lo := cos_interval (by linarith) (by norm_num) rg
  rw [rad_sixty, cos_pi_div_three] at hi
  rw [show rad 120 = π - π / 3 by unfold rad; ring, cos_pi_sub, cos_pi_div_three] at lo
  refine ⟨?_, lo⟩
  by_contra! bad
  have sn := sin_nonneg_deg (by linarith : 0 ≤ g) (by linarith)
  linarith only [sin_sq_add_cos_sq (rad g), H_sq, mul_nonneg (sub_nonneg.mpr lo)
    (sub_nonneg.mpr hi), mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg H_pos sn)]



private theorem projected (test : Principal s v w g) (hv : OnDisk v)
    (lg : 0 ≤ g) (rg : g ≤ 120) :
    H * reach v (!s) - v.x / 2 ≤ w.x ∧ (g ≤ 60 → H * reach v (!s) + v.x / 2 ≤ w.x) := by
  have nn : 0 ≤ reach v (!s) := by
    linarith only [linear hv, reach_ge hv (!s), v.nonneg, q_bounds.1]
  rcases le_or_gt g 60 with small | big
  · have hc := cos_interval lg (by norm_num) small
    have hs := sin_interval lg (by norm_num) small
    rw [rad_sixty, cos_pi_div_three] at hc
    rw [rad_sixty, sin60] at hs
    have pos := sin_nonneg_deg lg (by linarith)
    have bound := mul_le_mul_of_nonneg_left hc (add_nonneg H_pos.le v.nonneg)
    have le : reach v (!s) ≤ 1 / 2 := by
      by_contra! bad
      linarith only [test.apex, bound, v.nonneg, w.upper, H_bounds.1,
        mul_nonneg (sub_nonneg.mpr bad.le) pos]
    have strong : H * reach v (!s) + v.x / 2 ≤ w.x := by
      linarith only [test.apex, bound, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr le)]
    exact ⟨by linarith [v.nonneg], fun _ => strong⟩
  · obtain ⟨hs, hc⟩ := sin_mid big.le rg
    exact ⟨by linarith only [test.endpoint, mul_le_mul_of_nonneg_left hc v.nonneg,
      mul_le_mul_of_nonneg_left hs nn], fun bad => False.elim (not_lt_of_ge bad big)⟩

private theorem apexBound (test : Principal s v w g) (hv : OnDisk v)
    (lg : 0 ≤ g) {k j : ℝ} (hc : k < cos (rad g)) (kp : 0 ≤ k)
    (jp : 0 ≤ j) (kj : 1 ≤ k^2 + j^2) (rg : g ≤ 180) :
    0.86602 * k - 0.46 * j ≤ w.x := by
  have hs : sin (rad g) ≤ j := by
    by_contra! bad
    linarith only [sin_sq_add_cos_sq (rad g), kj,
      pow_le_pow_left₀ kp hc.le 2, pow_lt_pow_left₀ bad jp (by norm_num : (2:ℕ) ≠ 0)]
  have lp : 0.04 ≤ reach v (!s) := by
    linarith only [linear hv, reach_ge hv (!s), v.nonneg, q_bounds.1]
  have lh : 0.86602 ≤ H + v.x := by linarith [H_bounds.1, v.nonneg]
  linarith only [test.apex, mul_le_mul lh hc.le kp (add_nonneg H_pos.le v.nonneg),
    mul_le_mul_of_nonneg_right lp (sin_nonneg_deg lg rg), hs]


private theorem strict_cos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 180) (hab : a < b) :
    cos (rad b) < cos (rad a) := by
  have lo := rad_mono.monotone ha
  have hi := rad_mono.monotone hb
  rw [rad_zero] at lo
  rw [show rad 180 = π by unfold rad; ring] at hi
  exact cos_lt_cos_of_nonneg_of_le_pi lo hi (rad_mono hab)

private theorem strict_sin (lg : 60 < g) (rg : g < 120) : H < sin (rad g) := by
  have hi := strict_cos (by norm_num) (by linarith) lg
  have lo := strict_cos (by linarith) (by norm_num) rg
  rw [rad_sixty, cos_pi_div_three] at hi
  rw [show rad 120 = π - π / 3 by unfold rad; ring, cos_pi_sub, cos_pi_div_three] at lo
  by_contra! bad
  have sn := sin_nonneg_deg (by linarith : 0 ≤ g) (by linarith)
  linarith only [sin_sq_add_cos_sq (rad g), H_sq, mul_pos (sub_pos.mpr lo)
    (sub_pos.mpr hi), pow_le_pow_left₀ sn bad 2]

private theorem strict_apex (test : Principal s v w g) (hv : OnDisk v)
    (lg : 0 ≤ g) (rg : g < 60) (sht : reach v (!s) < 0.165) :
    v.x/2 + H * v.p < w.x := by
  have hc := strict_cos lg (by norm_num) rg
  have hs := sin_interval lg (by norm_num) rg.le
  rw [rad_sixty, cos_pi_div_three] at hc
  rw [rad_sixty, sin60] at hs
  linarith only [test.apex, mul_lt_mul_of_pos_left hc (add_pos_of_pos_of_nonneg H_pos v.nonneg),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/2 - reach v (!s) by linarith),
    mul_le_mul_of_nonneg_left (reach_ge hv (!s)) H_pos.le]

/-- Away from 60° the same chord inequality used for the optimum radius
is strict, because the slope bound times pStar is strictly above u. -/
private theorem strict_chord (lg : 60 < g) (rg : g ≤ 85) : t < u * cos (rad g) + pStar * sin (rad g) := by
  have hi := strict_cos (by norm_num : (0:ℝ) ≤ 60) (by linarith) lg
  rw [rad_sixty, cos_pi_div_three] at hi
  have lo := cos85.trans_le (cos_interval (by linarith) (by norm_num) rg)
  have hs := (sin_mid lg.le (by linarith)).1
  have slope : 0.31 * (1 / 2 - cos (rad g)) ≤ sin (rad g) - H := by
    linarith only [sin_sq_add_cos_sq (rad g), H_sq, hi,
      mul_nonneg (sub_nonneg.mpr hs)
        (show 0 ≤ 1.86603 - (sin (rad g) + H) by linarith [H_bounds.2, sin_le_one (rad g)]),
      mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr lo.le)]
  linarith only [t_eq, mul_le_mul_of_nonneg_left slope
      (show 0 ≤ pStar by linarith [pStar_bounds.1]),
    mul_pos (show 0 < 0.31 * pStar - u by linarith [pStar_bounds.1, u_bounds.2])
      (sub_pos.mpr hi)]


/-- The two endpoint angles of the middle interval are the only possible
angles at head depth u. At tail depth u a gap no larger than 85° forces
the unique 60° contact with a centered apex at maximum depth. -/
theorem by_principal (hv : OnDisk v) (hw : OnDisk w) (lg : 0 ≤ g) (rg : g ≤ 120)
    (test : Principal s v w g) : 48 < g ∧ Arrow s v w g := by
  obtain ⟨weak, strong⟩ := projected test hv lg rg
  have full := mul_le_mul_of_nonneg_left (reach_ge hv (!s)) H_pos.le
  have base : H * v.p - v.x/2 ≤ w.x := by linarith only [weak, full]
  obtain ⟨shallow, sht⟩ := short hv _ (reach_ge hv (!s)) (weak.trans (depth hw))
  have orient : v.ccw = s := by
    by_contra ne
    have eq : v.ccw = !s := by cases h : v.ccw <;> cases s <;> simp_all
    rw [reach, if_pos eq] at sht
    linarith only [sht, hv.half]
  have peak : g ≤ 85 → u ≤ v.x →
      v.x = u ∧ v.p = pStar ∧ w.x = t ∧ w.p = 1/2 ∧ g = 60 := by
    intro g85 hi
    have hp : pStar ≤ v.p := by linarith only [hi, aboveU hv hi]
    rcases lt_trichotomy g 60 with low | eq | big
    · exfalso
      linarith only [strict_apex test hv lg low sht, depth hw, hi,
        mul_le_mul_of_nonneg_left hp H_pos.le, t_eq]
    · have sep : v.x / 2 + H * v.p ≤ w.x := by linarith only [strong eq.le, full]
      obtain ⟨vx, vp, wx, wp⟩ := peak_data hv hw hi sep
      exact ⟨vx, vp, wx, wp, eq⟩
    · exfalso
      have cpos := cos85.trans_le (cos_interval lg (by norm_num) g85)
      linarith only [test.endpoint, depth hw, strict_chord big g85,
        mul_le_mul_of_nonneg_right (hp.trans (reach_ge hv (!s))) (sin_nonneg_deg lg (by linarith)),
        mul_le_mul_of_nonneg_right hi (show 0 ≤ cos (rad g) by linarith)]
  constructor
  · by_contra! small
    have hc := cos48.trans_le (cos_interval lg (by norm_num) small)
    have low := apexBound test hv lg hc (by norm_num) (j := 0.8)
      (by norm_num) (by norm_num) (by linarith)
    linarith only [low, w.upper]
  · refine ⟨⟨orient, by linarith only [sht, reach_ge hv (!s)]⟩, by linarith only [shallow],
      by linarith only [rise hv, base], ?_, ?_, ?_, peak⟩
    · intro g85
      by_contra! hi
      exact hi.ne (peak g85 hi.le).1.symm
    · intro g58 _
      left
      have hc := cos58.trans_le (cos_interval lg (by norm_num) g58)
      have low := apexBound test hv lg hc (by norm_num) (j := 0.8485)
        (by norm_num) (by norm_num) (by linarith)
      linarith only [low]
    · intro bottom
      obtain ⟨vx, vp⟩ := base_data hv base bottom
      refine ⟨vx, vp, ?_⟩
      rcases lt_trichotomy g 60 with low | eq | big
      · have sep := strict_apex test hv lg low sht
        rw [vx, vp, bottom] at sep
        unfold u at sep
        exfalso
        linarith only [sep]
      · exact Or.inl eq
      · right
        by_contra ne
        have hs := strict_sin big (lt_of_le_of_ne rg ne)
        have len : q ≤ reach v (!s) := vp.ge.trans (reach_ge hv (!s))
        have lt := mul_lt_mul_of_pos_left hs (show 0 < q by linarith [q_bounds.1])
        have le := mul_le_mul_of_nonneg_right len (sin_nonneg_deg lg (by linarith))
        have edge := test.endpoint
        rw [vx, bottom] at edge
        unfold u at edge
        linarith only [edge, lt, le]

end TrianglePacking.FourLocal.Rigid
