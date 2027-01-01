import TrianglePacking.Parameters
import TrianglePacking.Solid
import TrianglePacking.WitnessThree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Upper bound for three solid triangles -/

namespace TrianglePacking

/-- Three unit equilateral triangles with disjoint interiors fit in the
closed disk of radius 3(√3 − √2). -/
theorem upperThree : ∃ T : Fin 3 → Tri, Packing T R₃ := by
  have hlo : 0 < q₃ := by linarith only [q₃_bounds.1]
  have hhi : q₃ < 1 / 2 := by linarith only [q₃_bounds.2]
  obtain ⟨ha, hb, hc, ia, ib, ic, ab, ac, bc⟩ :=
    Three.feasible H_sq H_pos q₃_eq hlo hhi
  rw [R₃_eq]
  refine ⟨![Three.A H q₃, Three.B H q₃, Three.C H q₃],
    packing_of_certificates (mul_pos H_pos (add_pos one_pos hlo)) ?_ ?_⟩
  · intro i
    fin_cases i
    · exact ⟨ha, ia⟩
    · exact ⟨hb, ib⟩
    · exact ⟨hc, ic⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact ab | exact ac | exact bc

end TrianglePacking
