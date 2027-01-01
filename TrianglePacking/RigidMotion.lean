import TrianglePacking.Results
import TrianglePacking.RigidCoordinates
import TrianglePacking.RigidTranslate

/-! # Rigidity of the three-triangle normal form -/

noncomputable section
namespace TrianglePacking
open Charts ThreeLower Real

/-- The three charts in cyclically unlabelled form. The sign allows a
reflection, which reverses both the azimuth offsets and the tangents. -/
def NormalThree (T : Fin 3 → Tri) : Prop :=
  ∃ (i j k : Fin 3) (φ s : ℝ), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (s = 1 ∨ s = -1) ∧
    Chart (T i) φ (-t) 0 ∧
    Chart (T j) (φ + s * (π / 3)) 0 (s * (q₃ - 1 / 2)) ∧
    Chart (T k) (φ - s * (2 * π / 3)) 0 (s * (1 / 2 - q₃))

open Rigid

private theorem labels {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  let f : Fin 3 → Fin 3 := ![i, j, k]
  have inj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (ij h).elim | exact (ik h).elim | exact (jk h).elim
            | exact (ij h.symm).elim | exact (ik h.symm).elim | exact (jk h.symm).elim
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), rfl, rfl, rfl⟩

/-- Two normalized configurations differ by one orthogonal map and one
permutation. The same map acts on every point of every closed triangle. -/
theorem NormalThree.congruent {T U : Fin 3 → Tri} (ht : NormalThree T) (hu : NormalThree U) :
    ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin 3)), g 0 = 0 ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) := by
  obtain ⟨i, j, k, φ, s, ij, ik, jk, hs, a, b, c⟩ := ht
  obtain ⟨i', j', k', ψ, r, ij', ik', jk', hr, a', b', c'⟩ := hu
  obtain ⟨p, pi0, pi1, pi2⟩ := labels ij ik jk
  obtain ⟨q, qi0, qi1, qi2⟩ := labels ij' ik' jk'
  have pair : ∀ m x, ClosedTri (T (p m)) x ↔
      ClosedTri (U (q m)) (motion φ ψ s r hs hr x) := by
    intro m x
    fin_cases m
    · change ClosedTri (T (p 0)) x ↔ ClosedTri (U (q 0)) _
      rw [pi0, qi0]
      apply match_chart (α := 0) (A := -t) (z := 0) hs hr
      · simpa using a
      · simpa using a'
    · change ClosedTri (T (p 1)) x ↔ ClosedTri (U (q 1)) _
      rw [pi1, qi1]
      exact match_chart hs hr b b' x
    · change ClosedTri (T (p 2)) x ↔ ClosedTri (U (q 2)) _
      rw [pi2, qi2]
      apply match_chart (α := -(2 * π / 3)) (A := 0) (z := 1 / 2 - q₃) hs hr
      · rw [mul_neg, ← sub_eq_add_neg]
        exact c
      · rw [mul_neg, ← sub_eq_add_neg]
        exact c'
  refine ⟨motion φ ψ s r hs hr, p.symm.trans q, motion_zero hs hr, motion_d2 hs hr, ?_⟩
  intro m x
  have h := pair (p.symm m) x
  rw [p.apply_symm_apply] at h
  exact h

/-- Once the normal form has been established at the origin, any two
optimal packings in arbitrary disks are congruent, with the centers matched. -/
theorem rigid_of_normal (hn : ∀ T : Fin 3 → Tri, Packing T R₃ → NormalThree T)
    {T U : Fin 3 → Tri} {c d : Point} (ht : PackingAt T c R₃) (hu : PackingAt U d R₃) :
    ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin 3)), g c = d ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) := by
  obtain ⟨g, σ, hzero, hdist, htri⟩ :=
    (hn _ (centered_packing ht)).congruent (hn _ (centered_packing hu))
  refine ⟨moveCenters c d g, σ, ?_, moveCenters_d2 c d g hdist, ?_⟩
  · change g (c - c) + d = d
    rw [sub_self, hzero, zero_add]
  · intro i x
    exact moveCenters_closed (htri i) x

end TrianglePacking
