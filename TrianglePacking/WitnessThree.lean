import TrianglePacking.Geometry
import Mathlib.Tactic.LinearCombination

/-!
# An explicit packing of three triangles

The parameters are specified by polynomial equations and rational intervals.
The proofs below use the coordinates in the manuscript. In particular,
a separating line may pass through vertices of both triangles.
-/

namespace TrianglePacking.Three

/-- Two coordinate squares used for the endpoints of the common edge. -/
private theorem scaled_squares {H : ℝ} (hH : H ^ 2 = 3 / 4) (z : ℝ) :
    (H * z) ^ 2 = 3 / 4 * z ^ 2 ∧
    (H * z - H) ^ 2 = 3 / 4 * (z - 1) ^ 2 := by
  constructor
  · rw [mul_pow, hH]
  · linear_combination (z - 1) ^ 2 * hH

/-- The upper triangle, with its first vertex on the circle. -/
noncomputable def A (H q : ℝ) : Tri :=
  ⟨(0, H * (1 + q)), (-1 / 2, H * q), (1 / 2, H * q)⟩

/-- The lower-left triangle, in the order P, Q, V. -/
noncomputable def B (H q : ℝ) : Tri :=
  ⟨(-q / 2, H * q), ((1 - q) / 2, H * q - H), ((1 - q) / 2 - 1, H * q - H)⟩

/-- The lower-right triangle, in the order P, Q, U. -/
noncomputable def C (H q : ℝ) : Tri :=
  ⟨(-q / 2, H * q), ((1 - q) / 2, H * q - H), (-q / 2 + 1, H * q)⟩

private theorem sides {H q : ℝ} (hH : H ^ 2 = 3 / 4) :
    UnitTri (A H q) ∧ UnitTri (B H q) ∧ UnitTri (C H q) := by
  simp only [UnitTri, A, B, C, d2]
  repeat' apply And.intro
  all_goals first | ring1 | linear_combination hH

private theorem containment {H q : ℝ} (hH : H ^ 2 = 3 / 4)
    (hq : q ^ 2 - 10 * q + 1 = 0) (hlo : 0 < q) (hhi : q < 1 / 2) :
    Inside (A H q) (H * (1 + q)) ∧ Inside (B H q) (H * (1 + q)) ∧
    Inside (C H q) (H * (1 + q)) := by
  have hR : (H * (1 + q)) ^ 2 = 1 - q + q ^ 2 := by
    linear_combination (1 + q) ^ 2 * hH - hq / 4
  obtain ⟨hP, hQ⟩ := scaled_squares hH q
  simp only [Inside, AllV, A, B, C, dot, ← sq, hR, hP, hQ]
  repeat' apply And.intro
  all_goals linarith only [hlo, hhi, sq_nonneg q]

private theorem separation {H q : ℝ} (hpos : 0 < H) :
    Sep (A H q) (B H q) ∧ Sep (A H q) (C H q) ∧ Sep (B H q) (C H q) := by
  -- The first two lines are y = Hq. The last line passes through P and Q.
  refine ⟨⟨(0, -1), by norm_num, -(H * q), ?_, ?_⟩,
          ⟨(0, -1), by norm_num, -(H * q), ?_, ?_⟩,
          ⟨(H, 1 / 2), by norm_num, 0, ?_, ?_⟩⟩
  all_goals
    simp only [AllV, A, B, C, dot]
    repeat' apply And.intro
    all_goals linarith only [hpos]

/-- Feasibility at the three-triangle radius, including all three pairs. -/
theorem feasible {H q : ℝ} (hH : H ^ 2 = 3 / 4) (hpos : 0 < H)
    (hq : q ^ 2 - 10 * q + 1 = 0) (hlo : 0 < q) (hhi : q < 1 / 2) :
    UnitTri (A H q) ∧ UnitTri (B H q) ∧ UnitTri (C H q) ∧
    Inside (A H q) (H * (1 + q)) ∧ Inside (B H q) (H * (1 + q)) ∧
    Inside (C H q) (H * (1 + q)) ∧
    Sep (A H q) (B H q) ∧ Sep (A H q) (C H q) ∧ Sep (B H q) (C H q) := by
  obtain ⟨ha, hb, hc⟩ := sides (q := q) hH
  obtain ⟨ia, ib, ic⟩ := containment hH hq hlo hhi
  exact ⟨ha, hb, hc, ia, ib, ic, separation hpos⟩

end TrianglePacking.Three
