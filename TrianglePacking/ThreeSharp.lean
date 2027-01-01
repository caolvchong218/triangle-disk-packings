import TrianglePacking.ThreeModel

/-!
# Sharpness in the normal-coordinate model

All three poses are exterior. The two depth-zero poses B and C share a
side through the origin. Their tangential offsets have opposite signs
because their outward normal frames differ by a half-turn.
-/

noncomputable section
namespace TrianglePacking.ThreeLower
open Real

private def chartA : Pose := ⟨0, t, 0, by linarith only [t_bounds.1]⟩
private def chartB : Pose := ⟨-(2 * π / 3), 0, 1 / 2 - q₃, le_rfl⟩
private def chartC : Pose := ⟨π / 3, 0, q₃ - 1 / 2, le_rfl⟩

private theorem fitsA : chartA.Fits R₃ := by
  have hr : R₃ = H + t := by rw [R₃_eq]; unfold t; ring
  have ht : 0 ≤ t := chartA.hx
  simp only [Pose.Fits, chartA, hr]
  repeat' apply And.intro
  all_goals linarith only [H_sq, mul_nonneg H_pos.le ht]

private theorem fitsBC : chartB.Fits R₃ ∧ chartC.Fits R₃ := by
  simp only [Pose.Fits, chartB, chartC, radius_sq]
  repeat' apply And.intro
  all_goals linarith only [H_sq, q₃_bounds.1, q₃_bounds.2]

/-- In B's frame, the projection direction for A's primary side is (1/2,−H). -/
private theorem cutAB : chartA.Cuts chartB := by
  left
  simp only [chartA, chartB, Pose.Below, t]
  rw [show 0 - -(2 * π / 3) = π - π / 3 by ring, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin60]
  repeat' apply And.intro
  all_goals linarith only [H_pos]

/-- In C's frame the same projection has direction (−1/2,H). -/
private theorem cutAC : chartA.Cuts chartC := by
  left
  simp only [chartA, chartC, Pose.Below, t]
  rw [zero_sub, cos_neg, sin_neg, cos_pi_div_three, sin60]
  repeat' apply And.intro
  all_goals linarith only [H_pos]

private theorem cutBC : chartB.Cuts chartC := by
  left
  simp only [chartB, chartC, Pose.Below]
  rw [show -(2 * π / 3) - π / 3 = -π by ring, cos_neg, sin_neg, cos_pi, sin_pi]
  repeat' apply And.intro
  all_goals linarith only [H_pos]

/-- The critical radius itself is feasible in the same model as the lower bound. -/
theorem achieved : Layout R₃ := by
  exact ⟨radius_pos.le, Or.inl ⟨chartA, chartB, chartC, fitsA, fitsBC.1, fitsBC.2,
    Or.inl cutAB, Or.inl cutBC, Or.inr cutAC⟩⟩

/-- The least feasible radius in the side-normal charts. -/
theorem sharpThreeCharts : IsLeast {r : ℝ | Layout r} R₃ :=
  ⟨achieved, fun _ h => lowerThreeCharts h⟩

end TrianglePacking.ThreeLower
