import TrianglePacking.Parameters
import TrianglePacking.Solid
import TrianglePacking.WitnessFour
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Upper bound for four solid triangles -/

namespace TrianglePacking

/-- Four unit equilateral triangles with disjoint interiors fit in the
closed disk of radius (√3/2)(1 + w₄), where w₄ is the isolated quartic root. -/
theorem upperFour : ∃ T : Fin 4 → Tri, Packing T R₄ := by
  obtain ⟨hlo, hhi, hw⟩ := w₄_spec
  have hwpos : 0 < w₄ := by linarith only [hlo]
  obtain ⟨ha, hb, hc, hd, ia, ib, ic, id', ab, ac, ad, bc, bd, cd⟩ :=
    Four.feasible H_sq H_pos hw hlo hhi
  unfold R₄
  refine ⟨![Four.A H w₄, Four.B H w₄, Four.C H w₄, Four.D H w₄],
    packing_of_certificates (mul_pos H_pos (add_pos one_pos hwpos)) ?_ ?_⟩
  · intro i
    fin_cases i
    · exact ⟨ha, ia⟩
    · exact ⟨hb, ib⟩
    · exact ⟨hc, ic⟩
    · exact ⟨hd, id'⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact ab | exact ac | exact ad
            | exact bc | exact bd | exact cd

end TrianglePacking
