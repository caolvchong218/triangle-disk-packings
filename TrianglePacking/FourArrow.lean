import TrianglePacking.FourLocal

/-!
# Short-gap arrows from normal-frame projections

The principal side test uses the two projections in `Principal`. The
secondary side test uses the offset from the opposite secondary normal.
No separating-axis theorem or choice of plane coordinates is made here.
-/

noncomputable section
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

variable {v w : Normal} {g : ℝ} {s : Bool}

theorem radius_bound : R₄^2 < 0.96161 := by
  have hs : R₄ = H + t := by unfold R₄ t; ring
  have lo : 0 ≤ R₄ := by linarith [H_pos, t_bounds.1]
  have hi : R₄ ≤ 0.98061 := by linarith [H_bounds.2, t_bounds.2]
  linarith only [pow_le_pow_left₀ lo hi 2]

theorem Frame.cauchy (h : Frame v) : v.x - u < 0.20 * v.p := by
  by_contra! bad
  have lo : 1.0006 ≤ H + v.x + 0.20 * (1 / 2 - v.p) := by
    linarith only [bad, H_bounds.1, u_bounds.1]
  linarith only [h.apex, radius_bound,
    sq_nonneg (0.20 * (H + v.x) - (1 / 2 - v.p)), pow_le_pow_left₀ (by norm_num) lo 2]

/-- The circle lies strictly outside the box with corner (.056,.165)
in the relevant normal-frame coordinates. A tangent there handles all
larger depths, since the endpoint estimate grows more slowly. -/
theorem Frame.small (h : Frame v) (support : H * v.p - v.x / 2 < t) :
    v.x < 0.056 := by
  by_contra! bad
  have hp : 0 ≤ v.p := by linarith only [h.linear, q_bounds.1, v.nonneg]
  have bound : 0.86602 * v.p ≤ 0.11458 + v.x / 2 := by
    linarith only [support, t_bounds.2, mul_le_mul_of_nonneg_right H_bounds.1.le hp]
  linarith only [h.apex, radius_bound, bad, bound, H_bounds.1,
    sq_nonneg (H + v.x - 0.92202), sq_nonneg (v.p - 0.165)]

theorem Frame.short (h : Frame v) (r : ℝ) (le : v.p ≤ r)
    (support : H * r - v.x / 2 < t) : v.x < 0.056 ∧ r < 0.165 := by
  have hx := h.small (by linarith only [support, mul_le_mul_of_nonneg_left le H_pos.le])
  have hp : 0 ≤ r := by linarith only [le, h.linear, q_bounds.1, v.nonneg]
  exact ⟨hx, by linarith only [support, t_bounds.2, hx, mul_le_mul_of_nonneg_right H_bounds.1.le hp]⟩

theorem sin12 : 0.20 < sin (rad 12) := by
  have l : 0.209 ≤ rad 12 := by unfold rad; linarith [pi_gt_d4]
  have r : rad 12 ≤ 0.210 := by unfold rad; linarith [pi_lt_d4]
  have pos : 0 < rad 12 := by linarith
  linarith only [l, sin_gt_sub_cube pos, pow_le_pow_left₀ pos.le r 3]

/-- For the side facing away from the short endpoint, the test direction
at the second triangle is the signed angular difference 60° − g. When
that difference is nonnegative, the endpoint tested is on turn s. -/
structure Secondary (s : Bool) (v w : Normal) (g : ℝ) : Prop where
  orientation : v.ccw = s
  projection : v.x / 2 + H * v.p +
    reach w (if g ≤ 60 then s else !s) * sin (rad |60 - g|) ≤ w.x * cos (rad |60 - g|)

theorem secondaryArrow (hv : Frame v) (hw : Frame w) (lg : 0 ≤ g) (rg : g < 120)
    (test : Secondary s v w g) : 48 < g ∧ Arrow u s v w g := by
  let turn := if g ≤ 60 then s else !s
  have hs : 0 ≤ sin (rad |60 - g|) := by
    have hi : |60 - g| ≤ 90 := abs_le.mpr ⟨by linarith, by linarith⟩
    have lower := sin_interval (by norm_num) hi (abs_nonneg (60 - g))
    rwa [rad_zero, sin_zero] at lower
  have hp : 0 ≤ w.p := by linarith only [hw.linear, q_bounds.1, w.nonneg]
  have hreach : 0 ≤ reach w turn := hp.trans (hw.reach_ge turn)
  have proj : v.x / 2 + H * v.p + reach w turn * sin (rad |60 - g|) ≤ w.x := by
    exact test.projection.trans (by simpa using mul_le_mul_of_nonneg_left (cos_le_one (rad |60 - g|)) w.nonneg)
  have hsep : v.x / 2 + H * v.p ≤ w.x := by linarith only [proj, mul_nonneg hreach hs]
  have low : v.x < u := by
    by_contra! hi
    linarith only [hsep, hi, hw.depth, t_eq, mul_lt_mul_of_pos_left (hv.aboveU hi) H_pos,
      mul_nonneg H_pos.le (sub_nonneg.mpr hi)]
  have short := hv.short v.p le_rfl (by linarith only [hsep, hw.depth, v.nonneg])
  constructor
  · by_contra! small
    have sn := sin12.trans_le (sin_interval (by norm_num)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rw [abs_of_nonneg (by linarith : 0 ≤ 60 - g)]; linarith) :
        sin (rad 12) ≤ sin (rad |60 - g|))
    linarith only [proj, hv.rise, v.nonneg, hw.cauchy, mul_le_mul (hw.reach_ge turn)
      sn.le (by norm_num) hreach]
  · refine ⟨⟨test.orientation, by linarith [short.2]⟩, by linarith [short.1],
      by linarith only [hsep, hv.rise, v.nonneg], fun _ => low, ?_⟩
    intro near side
    right
    have eq : turn = s := if_pos (by linarith : g ≤ 60)
    rw [eq] at proj hreach
    have sn := sin2.trans_le (sin_interval (by norm_num)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rw [abs_of_nonneg (by linarith : 0 ≤ 60 - g)]; linarith) :
        sin (rad 2) ≤ sin (rad |60 - g|))
    linarith only [proj, hv.rise, v.nonneg,
      mul_le_mul (reach_long side).le sn.le (by norm_num) hreach]

/-- The raw projections from the side endpoint and the opposite vertex.
The negated owner normal has tangent component toward the reverse turn. -/
structure Principal (s : Bool) (v w : Normal) (g : ℝ) : Prop where
  endpoint : v.x * cos (rad g) + reach v (!s) * sin (rad g) ≤ w.x
  apex : (H + v.x) * cos (rad g) + (reach v (!s) - 1 / 2) * sin (rad g) ≤ w.x

theorem cos_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 180) (hab : a ≤ b) :
    cos (rad b) ≤ cos (rad a) := by
  have lo := rad_mono.monotone ha
  have hi := rad_mono.monotone hb
  rw [rad_zero] at lo
  rw [show rad 180 = π by unfold rad; ring] at hi
  exact cos_le_cos_of_nonneg_of_le_pi lo hi (rad_mono.monotone hab)

private theorem sin_nonneg {g : ℝ} (lg : 0 ≤ g) (rg : g ≤ 180) : 0 ≤ sin (rad g) := by
  have lo := rad_mono.monotone lg
  have hi := rad_mono.monotone rg
  rw [rad_zero] at lo
  rw [show rad 180 = π by unfold rad; ring] at hi
  exact sin_nonneg_of_nonneg_of_le_pi lo hi

private theorem sin_mid (lg : 60 ≤ g) (rg : g ≤ 120) :
    H ≤ sin (rad g) ∧ -(1 / 2) ≤ cos (rad g) := by
  have hi := cos_interval (by norm_num) (by linarith) lg
  have lo := cos_interval (by linarith) (by norm_num) rg
  rw [rad_sixty, cos_pi_div_three] at hi
  rw [show rad 120 = π - π / 3 by unfold rad; ring, cos_pi_sub, cos_pi_div_three] at lo
  refine ⟨?_, lo⟩
  by_contra! bad
  have sn := sin_nonneg (by linarith : 0 ≤ g) (by linarith)
  linarith only [sin_sq_add_cos_sq (rad g), H_sq, mul_nonneg (sub_nonneg.mpr lo)
    (sub_nonneg.mpr hi), mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg H_pos sn)]



private theorem cos_lower {g k l r : ℝ} (lo : l ≤ rad (90 - g)) (hi : rad (90 - g) ≤ r)
    (pos : 0 < l) (est : k ≤ l - r^3 / 6) : k < cos (rad g) := by
  have hx := pos.trans_le lo
  rw [← sin_pi_div_two_sub, show π / 2 - rad g = rad (90 - g) by unfold rad; ring]
  linarith only [lo, est, sin_gt_sub_cube hx, pow_le_pow_left₀ hx.le hi 3]

theorem cos85 : 0.08 < cos (rad 85) := by
  apply cos_lower (l := 0.087) (r := 0.088)
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

theorem cos58 : 0.5293 < cos (rad 58) := by
  apply cos_lower (l := 0.55848) (r := 0.5586)
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

theorem cos48 : 0.6 < cos (rad 48) := by
  apply cos_lower (l := 0.7) (r := 0.75)
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

theorem Principal.lower (test : Principal s v w g) (hv : Frame v)
    (lg : 0 ≤ g) (rg : g < 120) :
    H * reach v (!s) - v.x / 2 ≤ w.x ∧ (g ≤ 60 → H * reach v (!s) + v.x / 2 ≤ w.x) := by
  have nn : 0 ≤ reach v (!s) := by
    linarith only [hv.linear, hv.reach_ge (!s), v.nonneg, q_bounds.1]
  rcases le_or_gt g 60 with small | big
  · have hc := cos_interval lg (by norm_num) small
    have hs := sin_interval lg (by norm_num) small
    rw [rad_sixty, cos_pi_div_three] at hc
    rw [rad_sixty, sin60] at hs
    have pos := sin_nonneg lg (by linarith)
    have bound := mul_le_mul_of_nonneg_left hc (add_nonneg H_pos.le v.nonneg)
    have le : reach v (!s) ≤ 1 / 2 := by
      by_contra! bad
      linarith only [test.apex, bound, v.nonneg, w.upper, H_bounds.1,
        mul_nonneg (sub_nonneg.mpr bad.le) pos]
    have strong : H * reach v (!s) + v.x / 2 ≤ w.x := by
      linarith only [test.apex, bound, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr le)]
    exact ⟨by linarith [v.nonneg], fun _ => strong⟩
  · obtain ⟨hs, hc⟩ := sin_mid big.le rg.le
    exact ⟨by linarith only [test.endpoint, mul_le_mul_of_nonneg_left hc v.nonneg,
      mul_le_mul_of_nonneg_left hs nn], fun bad => False.elim (not_lt_of_ge bad big)⟩

private theorem Principal.apexBound (test : Principal s v w g) (hv : Frame v)
    (lg : 0 ≤ g) {k j : ℝ} (hc : k < cos (rad g)) (kp : 0 ≤ k)
    (jp : 0 ≤ j) (kj : 1 ≤ k^2 + j^2) (rg : g ≤ 180) :
    0.86602 * k - 0.46 * j ≤ w.x := by
  have hs : sin (rad g) ≤ j := by
    by_contra! bad
    linarith only [sin_sq_add_cos_sq (rad g), kj,
      pow_le_pow_left₀ kp hc.le 2, pow_lt_pow_left₀ bad jp (by norm_num : (2:ℕ) ≠ 0)]
  have lp : 0.04 ≤ reach v (!s) := by
    linarith only [hv.linear, hv.reach_ge (!s), v.nonneg, q_bounds.1]
  have lh : 0.86602 ≤ H + v.x := by linarith [H_bounds.1, v.nonneg]
  linarith only [test.apex, mul_le_mul lh hc.le kp (add_nonneg H_pos.le v.nonneg),
    mul_le_mul_of_nonneg_right lp (sin_nonneg lg rg), hs]

/-- An algebraic chord estimate on the 60°–85° arc. It avoids invoking
concavity of a trigonometric sum at a floating-point endpoint. -/
theorem mid_chord (lg : 60 ≤ g) (rg : g ≤ 85) : t ≤ u * cos (rad g) + pStar * sin (rad g) := by
  have hi := cos_interval (by norm_num) (by linarith) lg
  rw [rad_sixty, cos_pi_div_three] at hi
  have lo := cos85.trans_le (cos_interval (by linarith) (by norm_num) rg)
  have hs := (sin_mid lg (by linarith)).1
  have slope : 0.31 * (1 / 2 - cos (rad g)) ≤ sin (rad g) - H := by
    linarith only [sin_sq_add_cos_sq (rad g), H_sq, hi,
      mul_nonneg (sub_nonneg.mpr hs)
        (show 0 ≤ 1.86603 - (sin (rad g) + H) by linarith [H_bounds.2, sin_le_one (rad g)]),
      mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo.le)]
  linarith only [t_eq, mul_le_mul_of_nonneg_left slope
      (show 0 ≤ pStar by linarith [pStar_bounds.1]),
    mul_nonneg (show 0 ≤ 0.31 * pStar - u by linarith [pStar_bounds.1, u_bounds.2])
      (sub_nonneg.mpr hi)]

theorem principalArrow (hv : Frame v) (hw : Frame w) (lg : 0 ≤ g) (rg : g < 120)
    (test : Principal s v w g) : 48 < g ∧ Arrow u s v w g := by
  obtain ⟨weak, strong⟩ := test.lower hv lg rg
  obtain ⟨shallow, short⟩ := hv.short _ (hv.reach_ge (!s)) (weak.trans_lt hw.depth)
  have orient : v.ccw = s := by
    by_contra ne
    have eq : v.ccw = !s := by cases h : v.ccw <;> cases s <;> simp_all
    rw [reach, if_pos eq] at short
    linarith only [short, hv.half]
  have full := mul_le_mul_of_nonneg_left (hv.reach_ge (!s)) H_pos.le
  constructor
  · by_contra! small
    have hc := cos48.trans_le (cos_interval lg (by norm_num) small)
    have low := test.apexBound hv lg hc (by norm_num) (j := 0.8)
      (by norm_num) (by norm_num) (by linarith)
    linarith only [low, w.upper]
  · refine ⟨⟨orient, by linarith only [short, hv.reach_ge (!s)]⟩,
      by linarith only [shallow], by linarith only [hv.rise, full, weak], ?_, ?_⟩
    · intro g85
      by_contra! hi
      have hp : pStar ≤ reach v (!s) := by
        linarith only [hi, hv.aboveU hi, hv.reach_ge (!s)]
      rcases le_or_gt g 60 with small | big
      · linarith only [strong small, hw.depth, hi, t_eq, mul_le_mul_of_nonneg_left hp H_pos.le]
      · have pos := cos85.trans_le (cos_interval lg (by norm_num) g85)
        linarith only [test.endpoint, hw.depth, mid_chord big.le g85,
          mul_le_mul_of_nonneg_right hp (sin_nonneg lg (by linarith)),
          mul_le_mul_of_nonneg_right hi (show 0 ≤ cos (rad g) by linarith)]
    · intro g58 _
      left
      have hc := cos58.trans_le (cos_interval lg (by norm_num) g58)
      have low := test.apexBound hv lg hc (by norm_num) (j := 0.8485)
        (by norm_num) (by norm_num) (by linarith)
      linarith only [low]


private theorem secondary_outside (hv : Frame v) (hw : Frame w)
    {d : ℝ} (lg : 60 ≤ d) (rg : d ≤ 230)
    (hyp : v.x / 2 + H * v.p + w.p * |sin (rad d)| ≤ w.x * cos (rad d)) : False := by
  have hp : 0 ≤ w.p := by linarith only [hw.linear, q_bounds.1, w.nonneg]
  rcases le_or_gt d 90 with small | big
  · have hs := sin_interval (by norm_num) small lg
    rw [rad_sixty, sin60] at hs
    have ab : 0.2 ≤ |sin (rad d)| := by
      linarith only [hs, H_bounds.1, le_abs_self (sin (rad d))]
    linarith only [hyp, hv.rise, v.nonneg, hw.cauchy,
      mul_le_mul_of_nonneg_left ab hp,
      mul_le_mul_of_nonneg_left (cos_le_one (rad d)) w.nonneg]
  · have r1 := rad_mono.monotone big.le
    have r2 := rad_mono.monotone rg
    rw [rad_ninety] at r1
    have rb : rad d ≤ π + π / 2 := by
      unfold rad at r2 ⊢
      linarith only [r2, pi_pos]
    have neg := cos_nonpos_of_pi_div_two_le_of_le r1 rb
    linarith only [hyp, hv.rise, v.nonneg, u_bounds.1, mul_nonneg hp (abs_nonneg (sin (rad d))),
      mul_nonpos_of_nonneg_of_nonpos w.nonneg neg]

/-- A correctly oriented secondary normal cannot separate a large gap. -/
theorem secondary_large_impossible (hv : Frame v) (hw : Frame w)
    (lg : 120 ≤ g) (rg : g ≤ 170) (hyp : Secondary s v w g) : False := by
  have eq : |60 - g| = g - 60 := by rw [abs_of_nonpos (by linarith : 60 - g ≤ 0)]; ring
  have lo : 60 ≤ |60 - g| := by linarith
  have hi : |60 - g| ≤ 180 := by linarith
  have sn := sin_nonneg (by linarith) hi
  apply secondary_outside hv hw lo (by linarith)
  rw [abs_of_nonneg sn]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw.reach_ge _) sn)).trans hyp.projection

/-- In the opposite orientation the angular offset is g + 60°. The
absolute sine also covers offsets above a half-turn. -/
theorem wrong_secondary_impossible (hv : Frame v) (hw : Frame w)
    (lg : 0 ≤ g) (rg : g ≤ 170)
    (hyp : v.x / 2 + H * v.p + w.p * |sin (rad (g + 60))| ≤ w.x * cos (rad (g + 60))) :
    False :=
  secondary_outside hv hw (by linarith : 60 ≤ g + 60) (by linarith) hyp

end TrianglePacking.FourLocal

