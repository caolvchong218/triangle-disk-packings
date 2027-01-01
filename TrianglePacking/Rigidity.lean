import TrianglePacking.UniqueThree
import TrianglePacking.UniqueFour
import TrianglePacking.Explicit

/-! # Rigidity of optimal triangle packings

Both sides of the equivalence concern the full convex hulls. The isometry
acts on the entire plane, independently of the index of the triangle.
The minimum in the hypothesis is the least radius among *all* packings.
-/
namespace TrianglePacking

private theorem leastFourAt (c : Point) :
    IsLeast {r : ℝ | ∃ T : Fin 4 → Tri, PackingAt T c r} R₄ := by
  have h : {r : ℝ | ∃ T : Fin 4 → Tri, PackingAt T c r} =
      {r : ℝ | ∃ T : Fin 4 → Tri, Packing T r} :=
    Set.ext (fun r => exists_packingAt_iff (n := 4) (by decide) c r)
  rw [h]
  exact optimalFour

/-- Three or four triangles. For a least feasible radius and arbitrary
centers, every pair of optimal packings is congruent after relabeling. -/
theorem uniqueOptimal {n : ℕ} (hn : n = 3 ∨ n = 4) {r : ℝ} {c d : ℝ × ℝ}
    (least : IsLeast {s : ℝ | ∃ V : Fin n → Tri, PackingAt V c s} r)
    {T U : Fin n → Tri} (ht : PackingAt T c r) (hu : PackingAt U d r) :
    ∃ (g : (ℝ × ℝ) ≃ (ℝ × ℝ)) (σ : Equiv.Perm (Fin n)), g c = d ∧
      (∀ x y, ((g x).1 - (g y).1)^2 + ((g x).2 - (g y).2)^2 =
        (x.1-y.1)^2 + (x.2-y.2)^2) ∧
      ∀ i x, x ∈ convexHull ℝ ({(T i).a,(T i).b,(T i).c} : Set Point) ↔
        g x ∈ convexHull ℝ ({(U (σ i)).a,(U (σ i)).b,(U (σ i)).c} : Set Point) := by
  have h : ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin n)), g c = d ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) := by
    rcases hn with rfl | rfl
    · have eq : r = R₃ := least.unique (threeAt c)
      subst r
      exact uniqueThree ht hu
    · have eq : r = R₄ := least.unique (leastFourAt c)
      subst r
      exact uniqueFour ht hu
  obtain ⟨g,σ,center,dist,triangles⟩ := h
  refine ⟨g,σ,center,dist,?_⟩
  intro i x
  rw [← closedTri_eq_hull (T i),← closedTri_eq_hull (U (σ i))]
  exact triangles i x

end TrianglePacking
