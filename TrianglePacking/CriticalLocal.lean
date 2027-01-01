import TrianglePacking.Critical

/-!
# Estimates at the closed radius

The weak tangent bounds retain the equality cases. The estimates for
Cauchy–Schwarz and the short end still have numerical slack.
-/
noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open Real
open TrianglePacking.Cycle (Normal Long Test)

variable {v w : Normal} {g : ℝ} {s : Bool}

theorem reach_ge (hv : OnDisk v) (s : Bool) : v.p ≤ reach v s := by
  unfold reach
  split <;> linarith only [hv.half]

theorem linear (hv : OnDisk v) : q + 1.88 * v.x ≤ v.p := by
  have edge : H * v.x ≤ (1 / 2 - q) * (v.p - q) := by
    linarith only [hv.apex, radius0, sq_nonneg v.x, sq_nonneg (v.p - q)]
  by_contra! bad
  linarith only [edge, mul_lt_mul_of_pos_left bad
      (show 0 < 1 / 2 - q by linarith [q_bounds.2]),
    mul_nonneg (show 0 ≤ H - 1.88 * (1 / 2 - q) by linarith [q_bounds.1, H_bounds.1])
      v.nonneg]

theorem pos (hv : OnDisk v) : 0 < v.p := by
  linarith only [linear hv, v.nonneg, q_bounds.1]

theorem depth (hv : OnDisk v) : v.x ≤ t := by
  have hs : R₄ = H + t := by unfold R₄ t; ring
  have ha := hv.apex
  rw [hs] at ha
  by_contra! bad
  linarith only [ha, sq_nonneg (1 / 2 - v.p),
    mul_pos (sub_pos.mpr bad)
      (show 0 < 2 * H + v.x + t by linarith [H_pos, v.nonneg, t_bounds.1])]

theorem top (hv : OnDisk v) (hx : v.x = t) : v.p = 1/2 := by
  have ha := hv.apex
  rw [hx, show R₄ = H + t by unfold R₄ t; ring] at ha
  have hz : 1 / 2 - v.p = 0 := sq_eq_zero_iff.mp (by
    linarith only [ha, sq_nonneg (1 / 2 - v.p)])
  linarith only [hz]

theorem rise (hv : OnDisk v) : u + 1.12 * v.x ≤ H * v.p - v.x / 2 := by
  unfold u
  linarith only [mul_le_mul_of_nonneg_left (linear hv) H_pos.le,
    mul_le_mul_of_nonneg_right H_bounds.1.le v.nonneg, v.nonneg]

theorem aboveU (hv : OnDisk v) (hi : u ≤ v.x) :
    pStar + 1.8 * (v.x - u) ≤ v.p := by
  have edge : (H + u) * (v.x - u) ≤ (1/2 - pStar) * (v.p - pStar) := by
    linarith only [hv.apex, radiusU, sq_nonneg (v.x - u), sq_nonneg (v.p - pStar)]
  by_contra! bad
  linarith only [edge, mul_lt_mul_of_pos_left bad
      (show 0 < 1 / 2 - pStar by linarith [pStar_bounds.2]),
    mul_nonneg (show 0 ≤ H + u - 1.8 * (1 / 2 - pStar) by
      linarith [H_bounds.1, u_bounds.1, pStar_bounds.1]) (sub_nonneg.mpr hi)]

theorem cauchy (h : OnDisk v) : v.x - u < 0.20 * v.p := by
  by_contra! bad
  have lo : 1.0006 ≤ H + v.x + 0.20 * (1 / 2 - v.p) := by
    linarith only [bad, H_bounds.1, u_bounds.1]
  linarith only [h.apex, radius_bound,
    sq_nonneg (0.20 * (H + v.x) - (1 / 2 - v.p)), pow_le_pow_left₀ (by norm_num) lo 2]

/-- The circle lies strictly outside the box with corner (.056,.165)
in the relevant normal-frame coordinates. A tangent there handles all
larger depths, since the endpoint estimate grows more slowly. -/
theorem small (h : OnDisk v) (support : H * v.p - v.x / 2 ≤ t) :
    v.x < 0.056 := by
  by_contra! bad
  have hp : 0 ≤ v.p := by linarith only [linear h, q_bounds.1, v.nonneg]
  have bound : 0.86602 * v.p ≤ 0.11458 + v.x / 2 := by
    linarith only [support, t_bounds.2, mul_le_mul_of_nonneg_right H_bounds.1.le hp]
  linarith only [h.apex, radius_bound, bad, bound, H_bounds.1,
    sq_nonneg (H + v.x - 0.92202), sq_nonneg (v.p - 0.165)]

theorem short (h : OnDisk v) (r : ℝ) (le : v.p ≤ r)
    (support : H * r - v.x / 2 ≤ t) : v.x < 0.056 ∧ r < 0.165 := by
  have hx := small h (by linarith only [support, mul_le_mul_of_nonneg_left le H_pos.le])
  have hp : 0 ≤ r := by linarith only [le, linear h, q_bounds.1, v.nonneg]
  exact ⟨hx, by linarith only [support, t_bounds.2, hx, mul_le_mul_of_nonneg_right H_bounds.1.le hp]⟩


end TrianglePacking.FourLocal.Rigid
