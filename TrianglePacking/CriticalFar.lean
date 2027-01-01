import TrianglePacking.CriticalLocal

/-!
# Closed-disk estimates on long arcs

A principal test at a gap strictly above 120° still gives the large-gap
bounds. We retain the dependence on 180° minus the gap all the way to
diametrically opposite normals.
-/
noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open Real
open TrianglePacking.Cycle (Normal Long Test)

variable {v w : Normal} {g : ℝ} {s : Bool}

theorem sin_floor {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 90) : d / 90 ≤ sin (rad d) := by
  have l := rad_mono.monotone lo
  have r := rad_mono.monotone hi
  rw [rad_zero] at l
  rw [rad_ninety] at r
  have chord := Real.mul_le_sin l r
  rwa [show 2 / π * rad d = (d / 90 * π) / π by unfold rad; ring,
    mul_div_cancel_right₀ _ pi_pos.ne'] at chord

theorem sin_nonneg_deg {g : ℝ} (lg : 0 ≤ g) (rg : g ≤ 180) : 0 ≤ sin (rad g) := by
  have lo := rad_mono.monotone lg
  have hi := rad_mono.monotone rg
  rw [rad_zero] at lo
  rw [show rad 180 = π by unfold rad; ring] at hi
  exact sin_nonneg_of_nonneg_of_le_pi lo hi

private theorem longBound {k : ℝ} (test : Endpoint s w v g)
    (l : Long v s) (kpos : 0 ≤ k) (ks : k ≤ sin (rad (180 - g))) :
    0.835 * k ≤ w.x + v.x := by
  unfold Endpoint at test
  linarith only [test, mul_le_mul (reach_long l).le ks kpos
      (show 0 ≤ reach v s by linarith [reach_long l]),
    mul_le_mul_of_nonneg_left (cos_le_one (rad (180 - g))) v.nonneg]

private theorem highEndpoint (test : Endpoint s w v g) (h : OnDisk v)
    (lg : 120 ≤ g) (rg : g ≤ 140) (hi : u ≤ v.x) : u < w.x := by
  have hs := sin40.trans_le (sin_interval (by norm_num) (by linarith) (by linarith) :
    sin (rad 40) ≤ sin (rad (180 - g)))
  have hc : cos (rad (180 - g)) ≤ 0.77 := by
    by_contra! bad
    linarith only [sin_sq_add_cos_sq (rad (180 - g)),
      pow_le_pow_left₀ (by norm_num) bad.le 2, pow_le_pow_left₀ (by norm_num) hs.le 2]
  have hp := (aboveU h hi).trans (reach_ge h s)
  have pos : 0 ≤ reach v s := by linarith only [hp, hi, pStar_bounds.1]
  unfold Endpoint at test
  linarith only [test, mul_le_mul hp hs.le (by norm_num) pos,
    mul_le_mul_of_nonneg_left hc v.nonneg, pStar_bounds.1, u_bounds.2, hi]

private theorem angular (test : Endpoint s w v g) (h : OnDisk v)
    (lg : 120 ≤ g) (rg : g ≤ 170) (low : v.x < u) :
    u + 1.12 * v.x - 0.003 * (g - 120) ≤ w.x := by
  let z := q + 1.88 * v.x
  have hz : 0 ≤ z := by unfold z; linarith only [q_bounds.1, v.nonneg]
  have upper : z + v.x ≤ 0.15 := by unfold z; linarith only [q_bounds.2, low, u_bounds.2]
  have hz' : z ≤ reach v s := (linear h).trans (reach_ge h s)
  have base : u + 1.12 * v.x ≤ H * z - v.x / 2 := by
    unfold u z
    linarith only [mul_le_mul_of_nonneg_right H_bounds.1.le v.nonneg, v.nonneg]
  let d := rad (180 - g)
  have ds : 0 ≤ sin d := by
    have lower := sin_interval (a := 0) (b := 180 - g) (by norm_num) (by linarith) (by linarith)
    rw [rad_zero, sin_zero] at lower
    exact lower
  have dl : d ≤ π / 3 := by
    rw [← rad_sixty]
    exact rad_mono.monotone (by linarith)
  have dd : |π / 3 - d| ≤ 0.02 * (g - 120) := by
    rw [abs_of_nonneg (sub_nonneg.mpr dl)]
    unfold d rad
    linarith only [mul_nonneg (show 0 ≤ 3.6 - π by linarith [pi_lt_d2]) (sub_nonneg.mpr lg)]
  have hs := (le_abs_self _).trans ((abs_sin_sub_sin_le (π / 3) d).trans dd)
  have hc := (neg_le_abs _).trans ((abs_cos_sub_cos_le (π / 3) d).trans dd)
  rw [sin60] at hs
  rw [cos_pi_div_three] at hc
  change reach v s * sin d - v.x * cos d ≤ w.x at test
  linarith only [base, test, mul_le_mul_of_nonneg_right hz' ds,
    mul_le_mul_of_nonneg_left hs hz, mul_le_mul_of_nonneg_left hc v.nonneg,
    mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr lg)]

theorem large_test (h : OnDisk v) (lg : 120 < g) (rg : g ≤ 170)
    (test : Endpoint s w v g) : Test u s w v g := by
  constructor
  · intro eq
    exact False.elim (lg.ne eq.symm)
  · intro l
    have hs := sin10.trans_le (sin_interval (by norm_num) (by linarith) (by linarith) :
      sin (rad 10) ≤ sin (rad (180 - g)))
    linarith only [longBound test l (by norm_num) hs.le]
  · intro mid l
    have hs := sin40.trans_le (sin_interval (by norm_num) (by linarith) (by linarith) :
      sin (rad 40) ≤ sin (rad (180 - g)))
    linarith only [longBound test l (by norm_num) hs.le]
  · exact fun mid => highEndpoint test h lg.le mid
  · intro _ low
    linarith only [angular test h lg.le rg low]



theorem opposite_bound (lg : 120 < g) (rg : g ≤ 180)
    (test : Endpoint s w v g) (long : Long v s) :
    0.008 * (180 - g) ≤ w.x + v.x := by
  have hs : (180-g)/90 ≤ sin (rad (180-g)) := sin_floor (by linarith) (by linarith)
  linarith only [rg, longBound test long (by linarith) hs]

private theorem secondary_outside (hv : OnDisk v) (hw : OnDisk w)
    {d : ℝ} (lg : 60 ≤ d) (rg : d ≤ 240)
    (hyp : v.x / 2 + H * v.p + w.p * |sin (rad d)| ≤ w.x * cos (rad d)) : False := by
  have hp : 0 ≤ w.p := by linarith only [linear hw, q_bounds.1, w.nonneg]
  rcases le_or_gt d 90 with small | big
  · have hs := sin_interval (by norm_num) small lg
    rw [rad_sixty, sin60] at hs
    have ab : 0.2 ≤ |sin (rad d)| := by
      linarith only [hs, H_bounds.1, le_abs_self (sin (rad d))]
    linarith only [hyp, rise hv, v.nonneg, cauchy hw,
      mul_le_mul_of_nonneg_left ab hp,
      mul_le_mul_of_nonneg_left (cos_le_one (rad d)) w.nonneg]
  · have r1 := rad_mono.monotone big.le
    have r2 := rad_mono.monotone rg
    rw [rad_ninety] at r1
    have rb : rad d ≤ π + π / 2 := by
      unfold rad at r2 ⊢
      linarith only [r2, pi_pos]
    have neg := cos_nonpos_of_pi_div_two_le_of_le r1 rb
    linarith only [hyp, rise hv, v.nonneg, u_bounds.1, mul_nonneg hp (abs_nonneg (sin (rad d))),
      mul_nonpos_of_nonneg_of_nonpos w.nonneg neg]

/-- A correctly oriented secondary normal cannot separate a large gap. -/
theorem secondary_large_impossible (hv : OnDisk v) (hw : OnDisk w)
    (lg : 120 ≤ g) (rg : g ≤ 180) (hyp : Secondary s v w g) : False := by
  have eq : |60 - g| = g - 60 := by rw [abs_of_nonpos (by linarith : 60 - g ≤ 0)]; ring
  have lo : 60 ≤ |60 - g| := by linarith
  have hi : |60 - g| ≤ 180 := by linarith
  have sn := sin_nonneg_deg (by linarith) hi
  apply secondary_outside hv hw lo (by linarith)
  rw [abs_of_nonneg sn]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (reach_ge hw _) sn)).trans hyp.projection

/-- In the opposite orientation the angular offset is g + 60°. The
absolute sine also covers offsets above a half-turn. -/
theorem wrong_secondary_impossible (hv : OnDisk v) (hw : OnDisk w)
    (lg : 0 ≤ g) (rg : g ≤ 180)
    (hyp : v.x / 2 + H * v.p + w.p * |sin (rad (g + 60))| ≤ w.x * cos (rad (g + 60))) :
    False :=
  secondary_outside hv hw (by linarith : 60 ≤ g + 60) (by linarith) hyp


/-- Reduce the four possible supports, retaining the two viable sides. -/
theorem reduce (hv : OnDisk v) (hw : OnDisk w) (lg : 0 ≤ g)
    (rg : g ≤ 180) (hyp : Alternative s v w g) :
    Principal s v w g ∨ Secondary s v w g := by
  rcases hyp with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (wrong_secondary_impossible hv hw lg rg h).elim
  · linarith only [h, v.nonneg, H_bounds.1, w.upper,
      mul_le_mul_of_nonneg_left hv.half H_pos.le]

theorem large_endpoint (hv : OnDisk v) (hw : OnDisk w) (lg : 120 < g)
    (rg : g ≤ 180) (hyp : Alternative s v w g) : Endpoint (!s) w v g := by
  rcases reduce hv hw (by linarith) rg hyp with h | h
  · unfold Endpoint
    rw [show rad (180-g) = π - rad g by unfold rad; ring, sin_pi_sub, cos_pi_sub]
    linarith only [h.endpoint]
  · exact (secondary_large_impossible hv hw lg.le rg h).elim

end TrianglePacking.FourLocal.Rigid
