import TrianglePacking.OptimalThree
import TrianglePacking.OptimalFour
import TrianglePacking.AnyCenter

/-! # Main theorems

In these statements `PackingAt` uses an arbitrary center, closed convex
combinations, the ambient topological interior, and a nonnegative radius.
Both exact optima include an attaining configuration.
-/
namespace TrianglePacking

theorem threeAt (c : Point) :
    IsLeast {r : ℝ | ∃ T : Fin 3 → Tri, PackingAt T c r}
      (3 * (Real.sqrt 3 - Real.sqrt 2)) := by
  have h : {r : ℝ | ∃ T : Fin 3 → Tri, PackingAt T c r} =
      {r : ℝ | ∃ T : Fin 3 → Tri, Packing T r} :=
    Set.ext (fun r => exists_packingAt_iff (n := 3) (by decide) c r)
  rw [h]
  exact optimalThree

theorem fourAt (c : Point) :
    ∃! w : ℝ, (13/100 < w ∧ w < 14/100 ∧ w^4 + 30*w^2 - 72*w + 9 = 0) ∧
      IsLeast {r : ℝ | ∃ T : Fin 4 → Tri, PackingAt T c r}
        (Real.sqrt 3 / 2 * (1+w)) := by
  have h : {r : ℝ | ∃ T : Fin 4 → Tri, PackingAt T c r} =
      {r : ℝ | ∃ T : Fin 4 → Tri, Packing T r} :=
    Set.ext (fun r => exists_packingAt_iff (n := 4) (by decide) c r)
  rw [h]
  exact optimalFour_explicit

theorem radius_gap : R₃ < R₄ := by
  rw [R₃_eq]
  exact mul_lt_mul_of_pos_left
    (show 1+q₃ < 1+w₄ by linarith only [q₃_bounds.2,w₄_spec.1]) H_pos

theorem noFourthAtThree (c : Point) :
    ¬ ∃ T : Fin 4 → Tri, PackingAt T c R₃ := by
  intro h
  obtain ⟨T,p⟩ := (exists_packingAt_iff (n := 4) (by decide) c R₃).mp h
  exact radius_gap.not_ge (lowerFour p)

end TrianglePacking
