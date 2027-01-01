import TrianglePacking.SeparationInterior

/-!
# A separating line from disjoint triangle interiors

The closed triangles are convex. Disjoint interiors imply that the first
interior misses even the second closed triangle. Apply geometric Hahn–Banach
and evaluate the separating functional on the two coordinate vectors.
-/

noncomputable section
namespace TrianglePacking
open Set

/-- Convex combinations preserve nonnegative barycentric coordinates. -/
theorem closedTri_convex (T : Tri) : Convex ℝ {x : Point | ClosedTri T x} := by
  rw [convex_iff_add_mem]
  rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ _ ⟨d, e, f, hd, he, hf, ht, rfl⟩ u v hu hv huv
  refine ⟨u * a + v * d, u * b + v * e, u * c + v * f,
    add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hd),
    add_nonneg (mul_nonneg hu hb) (mul_nonneg hv he),
    add_nonneg (mul_nonneg hu hc) (mul_nonneg hv hf), ?_, ?_⟩
  · linear_combination u * hs + v * ht + huv
  · apply Prod.ext <;> simp [bary] <;> ring

theorem closedTri_vertices (T : Tri) : AllV T (ClosedTri T) := by
  refine ⟨⟨1, 0, 0, ?_, ?_, ?_, ?_, ?_⟩, ⟨0, 1, 0, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨0, 0, 1, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals norm_num [bary]

theorem UnitTri.interior_nonempty {T : Tri} (ht : UnitTri T) :
    (interior {x : Point | ClosedTri T x}).Nonempty := by
  rw [ht.interior_eq]
  exact ⟨bary T (1 / 3) (1 / 3) (1 / 3), 1 / 3, 1 / 3, 1 / 3,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

private theorem dual_as_dot (f : StrongDual ℝ Point) (x : Point) :
    dot (f (1, 0), f (0, 1)) x = f x := by
  have he : x.1 • ((1, 0) : Point) + x.2 • ((0, 1) : Point) = x := by
    apply Prod.ext <;> simp
  calc
    _ = x.1 * f (1, 0) + x.2 * f (0, 1) := by simp only [dot]; ring
    _ = f (x.1 • ((1, 0) : Point) + x.2 • ((0, 1) : Point)) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = f x := congrArg f he

/-- A separating line exists even when the triangles share boundary points. -/
theorem sep_of_disjoint {T U : Tri} (ht : UnitTri T) (hu : UnitTri U)
    (hd : ∀ x : Point, OpenTri T x → ¬ OpenTri U x) : Sep T U := by
  have hdis : Disjoint (interior {x : Point | ClosedTri T x})
      (interior {x : Point | ClosedTri U x}) := by
    rw [ht.interior_eq, hu.interior_eq]
    exact Set.disjoint_left.mpr (fun x hx hy => hd x hx hy)
  have hcl := hdis.closure_right isOpen_interior
  rw [(closedTri_convex U).closure_interior_eq_closure_of_nonempty_interior
    hu.interior_nonempty] at hcl
  obtain ⟨f, k, hf, hT, hU⟩ := geometric_hahn_banach_of_nonempty_interior
    (closedTri_convex T) (closedTri_convex U) (hcl.mono_right subset_closure)
    ht.interior_nonempty ⟨U.a, (closedTri_vertices U).1⟩
  refine ⟨(f (1, 0), f (0, 1)), ?_, k, ?_, ?_⟩
  · intro hn
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    rw [← dual_as_dot f x, hn]
    simp [dot]
  · simp only [AllV, dual_as_dot]
    obtain ⟨a, b, c⟩ := closedTri_vertices T
    exact ⟨hT _ a, hT _ b, hT _ c⟩
  · simp only [AllV, dual_as_dot]
    obtain ⟨a, b, c⟩ := closedTri_vertices U
    exact ⟨hU _ a, hU _ b, hU _ c⟩

theorem sep_iff_disjoint {T U : Tri} (ht : UnitTri T) (hu : UnitTri U) :
    Sep T U ↔ ∀ x : Point, OpenTri T x → ¬ OpenTri U x :=
  ⟨fun h => h.disjoint ht, sep_of_disjoint ht hu⟩

/-- Every pair in a Cartesian packing has a separating-line certificate. -/
theorem Packing.sep {n : ℕ} {T : Fin n → Tri} {r : ℝ} (hp : Packing T r)
    {i j : Fin n} (hne : i ≠ j) : Sep (T i) (T j) :=
  sep_of_disjoint (hp.2.1 i) (hp.2.1 j) (hp.2.2.2 i j hne)

/-- Containment in a packing implies all three vertex inequalities. -/
theorem Packing.inside {n : ℕ} {T : Fin n → Tri} {r : ℝ} (hp : Packing T r)
    (i : Fin n) : Inside (T i) r := by
  obtain ⟨ha, hb, hc⟩ := closedTri_vertices (T i)
  exact ⟨hp.2.2.1 i _ ha, hp.2.2.1 i _ hb, hp.2.2.1 i _ hc⟩

/-- The finite vertex and line certificates characterize the full packing
predicate, including the topological interiors of the triangles. -/
theorem packing_iff_certificates {n : ℕ} {T : Fin n → Tri} {r : ℝ} :
    Packing T r ↔ 0 < r ∧ (∀ i, UnitTri (T i) ∧ Inside (T i) r) ∧
      ∀ i j, i < j → Sep (T i) (T j) := by
  constructor
  · intro hp
    exact ⟨hp.1, fun i => ⟨hp.2.1 i, hp.inside i⟩, fun _ _ h => hp.sep h.ne⟩
  · rintro ⟨hr, htri, hsep⟩
    exact packing_of_certificates hr htri hsep

end TrianglePacking
