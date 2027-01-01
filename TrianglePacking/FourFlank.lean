import TrianglePacking.FourLocal

/-!
# The two ends of the sector in the four-triangle argument

Angles are in degrees. An outward deviation is positive. The reflected
normal is the negative of the exterior principal normal. The flag points
into the span, so an outward deviation tests the endpoint on that side.
-/
noncomputable section
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

/-- A side of the central triangle tests an exterior endpoint, or the
exterior principal side tests the shared vertex of two central sides.
Here d is unsigned and B is the support of the other incident side. -/
def FlankTest (turn : Bool) (v : Normal) (d A B : ℝ) : Prop :=
  A + reach v turn * sin (rad d) ≤ v.x * cos (rad d) ∨
  A * sin (rad (120 - d)) + B * sin (rad d) ≤ v.x * H

/-- Local projection data for an extreme reflected normal. Far inside
the sector only the sign of the deviation is needed. The adjacent side
on an inward deviation has positive support but need not be the largest. -/
structure RawFlank (turn : Bool) (v : Normal) (e A C : ℝ) : Prop where
  positive : 0 < v.x
  support : 0 < A
  largest : 0.375 < C
  lower : -240 ≤ e
  upper : e ≤ 120
  outward : 0 ≤ e → FlankTest turn v e A C
  inward : -8 < e → e < 0 → ∃ B : ℝ, 0 < B ∧ FlankTest (!turn) v (-e) A B

variable {turn : Bool} {v : Normal} {e d A B C : ℝ}

private theorem flank_sin_nonneg (lo : 0 ≤ d) (hi : d ≤ 120) : 0 ≤ sin (rad d) := by
  apply sin_nonneg_of_nonneg_of_le_pi
  · simpa only [rad_zero] using rad_mono.monotone lo
  · calc
      rad d ≤ rad 180 := rad_mono.monotone (by linarith)
      _ = π := by unfold rad; ring

/-- A lower bound at a fixed angle remains valid up to 120 degrees
if its left endpoint is at most 60 degrees. -/
private theorem flank_sin_lower {l r k : ℝ} (lo : d ≤ e) (hi : e ≤ 120)
    (hd : 0 ≤ d) (hd' : d ≤ 60) (hl : 0 < l) (left : l ≤ rad d)
    (right : rad d ≤ r) (bound : k ≤ l - r^3 / 6) : k < sin (rad e) := by
  have pos := hl.trans_le left
  have base : k < sin (rad d) := by
    linarith only [bound, left, sin_gt_sub_cube pos, pow_le_pow_left₀ pos.le right 3]
  apply base.trans_le
  rcases le_total e 90 with low | high
  · exact sin_interval hd low lo
  · rw [show rad e = π - rad (180 - e) by unfold rad; ring, Real.sin_pi_sub]
    exact sin_interval hd (by linarith) (by linarith)

private theorem flank_sin19 (lo : 19 ≤ e) (hi : e ≤ 120) : 0.325 < sin (rad e) := by
  apply flank_sin_lower (l := 0.3316) (r := 0.3317) lo hi
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

private theorem flank_sin8 (lo : 8 ≤ e) (hi : e ≤ 120) : 0.135 < sin (rad e) := by
  apply flank_sin_lower (l := 0.1396) (r := 0.1397) lo hi
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

private theorem flank_sin3 (lo : 3 ≤ e) (hi : e ≤ 120) : 0.05 < sin (rad e) := by
  apply flank_sin_lower (l := 0.0523) (r := 0.0524) lo hi
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

private theorem flank_coeff (lo : 0 ≤ d) (hi : d ≤ 8) :
    H ≤ sin (rad (120 - d)) := by
  rw [show rad (120 - d) = π - rad (60 + d) by unfold rad; ring, Real.sin_pi_sub,
    ← sin60, ← rad_sixty]
  exact sin_interval (by norm_num) (by linarith) (by linarith)

private theorem flank_small (lo : 0 ≤ d) (hi : d ≤ 8) : d ≤ 62 * sin (rad d) := by
  have low : d / 60 ≤ rad d := by
    unfold rad
    linarith only [mul_nonneg lo (sub_nonneg.mpr pi_gt_three.le)]
  have high : rad d ≤ 0.15 := by
    have h := rad_mono.monotone hi
    unfold rad at *
    linarith only [h, pi_lt_d2]
  have pos : 0 ≤ rad d := by linarith
  linarith only [low, pos, sin_ge_sub_cube pos,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos high 2) pos]

/-- Cauchy-Schwarz for the apex gives the slope needed at 19 degrees. -/
private theorem flank_slope (hv : Frame v) : 2.94 * v.x < v.p := by
  have radius : R₄^2 < 0.9617 := by
    linarith only [radius0, H_sq, pow_le_pow_left₀
      (show 0 ≤ 1 / 2 - q by linarith [q_bounds.2])
      (show 1 / 2 - q ≤ 0.459975 by linarith [q_bounds.1]) 2]
  by_contra! bad
  have bound : 3.046 ≤ 2.94 * (H + v.x) + (1 / 2 - v.p) := by
    linarith only [bad, H_bounds.1]
  linarith only [radius, hv.apex, pow_le_pow_left₀ (by norm_num) bound 2,
    sq_nonneg ((H + v.x) - 2.94 * (1 / 2 - v.p))]

private theorem RawFlank.coarse (h : RawFlank turn v e A C) (hv : Frame v) : e < 19 := by
  by_contra! bad
  have hs := flank_sin19 bad h.upper
  have hc : cos (rad e) ≤ 0.95 := by
    by_contra! big
    linarith only [sin_sq_add_cos_sq (rad e), pow_le_pow_left₀ (by norm_num) big.le 2,
      pow_le_pow_left₀ (by norm_num) hs.le 2]
  rcases h.outward (by linarith) with side | vertex
  · have hr := (flank_slope hv).trans_le (hv.reach_ge turn)
    linarith only [side, h.support, h.positive, mul_le_mul_of_nonneg_left hc v.nonneg,
      mul_le_mul hr.le hs.le (by norm_num) (by linarith only [hr, v.nonneg])]
  · have ha := flank_sin_nonneg (d := 120 - e) (by linarith [h.upper]) (by linarith)
    linarith only [vertex, mul_nonneg h.support.le ha, v.upper,
      mul_le_mul_of_nonneg_left H_bounds.2.le v.nonneg,
      mul_le_mul h.largest.le hs.le (by norm_num) (by linarith only [h.largest])]

/-- Both possible owners give the same bound whenever S is a common
baseline and K is a common lower bound for the sine coefficient. -/
private theorem FlankTest.loss {S K : ℝ} (h : FlankTest turn v d A B)
    (lo : 0 ≤ d) (hi : d ≤ 120) (sa : S ≤ A) (sb : S * H ≤ A * sin (rad (120-d)))
    (ka : K ≤ reach v turn) (kb : K * H ≤ B) : S + K * sin (rad d) ≤ v.x := by
  have hs := flank_sin_nonneg lo hi
  rcases h with side | vertex
  · linarith only [side, sa, mul_le_mul_of_nonneg_right ka hs,
      mul_le_mul_of_nonneg_left (cos_le_one (rad d)) v.nonneg]
  · apply le_of_mul_le_mul_right _ H_pos
    linarith only [vertex, sb, mul_le_mul_of_nonneg_right kb hs]

private theorem RawFlank.long_loss (h : RawFlank turn v e A C) (l : Long v turn)
    (lo : 0 ≤ e) : 0.43 * sin (rad e) ≤ v.x := by
  have ha := flank_sin_nonneg (d := 120 - e) (by linarith [h.upper]) (by linarith)
  simpa only [zero_add] using (h.outward lo).loss (S := 0) (K := 0.43) lo h.upper
    h.support.le (by simpa using mul_nonneg h.support.le ha)
    (by linarith only [reach_long l]) (by linarith only [h.largest, H_bounds.2])

private theorem FlankTest.near (h : FlankTest turn v d A B) (hv : Frame v)
    (ha : 0 < A) (hb : 0 < B) (lo : 0 ≤ d) (hi : d ≤ 8) : A ≤ v.x := by
  have hp : 0 ≤ reach v turn := by linarith only [hv.reach_ge turn, flank_slope hv, v.nonneg]
  simpa using h.loss (K := 0) lo (by linarith) le_rfl
    (mul_le_mul_of_nonneg_left (flank_coeff lo hi) ha.le) hp (by simpa using hb.le)

private theorem RawFlank.near (h : RawFlank turn v e A C) (hv : Frame v)
    (lo : -8 < e) (hi : e < 8) : A ≤ v.x := by
  rcases le_or_gt 0 e with pos | neg
  · exact (h.outward pos).near hv h.support (by linarith [h.largest]) pos hi.le
  · obtain ⟨B, hb, test⟩ := h.inward lo neg
    exact test.near hv h.support hb (by linarith) (by linarith)

/-- The seven hypotheses used by the combinatorial sector proof follow
from the apex bound and the raw local alternatives. -/
theorem RawFlank.flank (h : RawFlank turn v e A C) (hv : Frame v) :
    Flank turn v e A C := by
  refine ⟨h.positive, h.support, h.coarse hv, ?_, ?_, h.near hv, ?_⟩
  · intro l small
    by_contra! bad
    linarith only [small, flank_sin3 bad h.upper, h.long_loss l (by linarith)]
  · intro l small
    by_contra! bad
    linarith only [small, flank_sin8 bad h.upper, h.long_loss l (by linarith)]
  · intro l lo hi large
    rcases le_or_gt 0 e with pos | neg
    · have loss := (h.outward pos).loss (K := 0.8) pos h.upper le_rfl
        (mul_le_mul_of_nonneg_left (flank_coeff pos hi.le) h.support.le)
        (by linarith only [reach_long l]) (by linarith only [large, H_bounds.2])
      linarith only [loss, flank_small pos hi.le, pos]
    · linarith only [neg, h.near hv lo hi]

end TrianglePacking.FourLocal
