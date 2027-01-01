import TrianglePacking.Results
import TrianglePacking.Hull

/-!
# Minimum radii stated with standard plane geometry

The two public statements use only pairs of real coordinates, squared
Euclidean distance, convex hulls and topological interiors. Each row of
the vertex array describes one triangle in any order.
-/

namespace TrianglePacking

private theorem explicit_radii (n : ℕ) (c : Point) :
    {r : ℝ | ∃ V : Fin n → Fin 3 → Point,
      0 ≤ r ∧
      (∀ i j k, j ≠ k → d2 (V i j) (V i k) = 1) ∧
      (∀ i x, x ∈ convexHull ℝ (Set.range (V i)) → d2 x c ≤ r^2) ∧
      ∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (Set.range (V i))))
        (interior (convexHull ℝ (Set.range (V j))))} =
    {r : ℝ | ∃ T : Fin n → Tri, PackingAt T c r} := by
  have hull (v : Fin 3 → Point) : convexHull ℝ (Set.range v) =
      {x : Point | ClosedTri ⟨v 0,v 1,v 2⟩ x} := by
    have range3 : Set.range v = ({v 0,v 1,v 2} : Set Point) := by
      apply Set.ext
      intro x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j,rfl⟩
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
    rw [range3, closedTri_eq_hull]
  have rev {u v : Point} (h : d2 u v = 1) : d2 v u = 1 := by
    unfold d2 at h ⊢
    linear_combination h
  apply Set.ext
  intro r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨V,hr,edges,inc,dis⟩
    simp_rw [hull] at inc dis
    exact ⟨fun i => ⟨V i 0,V i 1,V i 2⟩,hr,
      fun i => ⟨edges i 0 1 (by decide),edges i 1 2 (by decide),edges i 2 0 (by decide)⟩,
      inc,dis⟩
  · rintro ⟨T,hr,edges,inc,dis⟩
    let V : Fin n → Fin 3 → Point := fun i => ![(T i).a,(T i).b,(T i).c]
    refine ⟨V,hr,?_,?_,?_⟩
    · intro i j k h
      obtain ⟨ab,bc,ca⟩ := edges i
      fin_cases j <;> fin_cases k <;>
        first | exact (h rfl).elim | exact ab | exact bc | exact ca |
          exact rev ab | exact rev bc | exact rev ca
    · simp_rw [hull]
      exact inc
    · simp_rw [hull]
      exact dis

/-- The exact least radius for three independently oriented unit triangles. -/
theorem threeExplicit (c : ℝ × ℝ) :
    let d := fun u v : ℝ × ℝ => (u.1-v.1)^2 + (u.2-v.2)^2
    IsLeast {r : ℝ | ∃ V : Fin 3 → Fin 3 → ℝ × ℝ,
      0 ≤ r ∧
      (∀ i j k, j ≠ k → d (V i j) (V i k) = 1) ∧
      (∀ i x, x ∈ convexHull ℝ (Set.range (V i)) → d x c ≤ r^2) ∧
      ∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (Set.range (V i))))
        (interior (convexHull ℝ (Set.range (V j))))}
      (3 * (Real.sqrt 3 - Real.sqrt 2)) := by
  have h := threeAt c
  rw [← explicit_radii 3 c] at h
  exact h

/-- The isolated quartic root determines the least radius for four triangles. -/
theorem fourExplicit (c : ℝ × ℝ) :
    let d := fun u v : ℝ × ℝ => (u.1-v.1)^2 + (u.2-v.2)^2
    ∃! w : ℝ, (13/100 < w ∧ w < 14/100 ∧ w^4 + 30*w^2 - 72*w + 9 = 0) ∧
      IsLeast {r : ℝ | ∃ V : Fin 4 → Fin 3 → ℝ × ℝ,
        0 ≤ r ∧
        (∀ i j k, j ≠ k → d (V i j) (V i k) = 1) ∧
        (∀ i x, x ∈ convexHull ℝ (Set.range (V i)) → d x c ≤ r^2) ∧
        ∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (Set.range (V i))))
          (interior (convexHull ℝ (Set.range (V j))))}
        (Real.sqrt 3 / 2 * (1+w)) := by
  have h := fourAt c
  rw [← explicit_radii 4 c] at h
  exact h

end TrianglePacking
