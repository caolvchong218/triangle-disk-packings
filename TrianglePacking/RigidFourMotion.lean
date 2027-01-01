import TrianglePacking.Results
import TrianglePacking.RigidCoordinates
import TrianglePacking.RigidTranslate

/-! # Rigidity of the four-triangle normal form -/

noncomputable section
namespace TrianglePacking
open Charts Real

/-- The four side charts, in the order D, B, A, C. The sign allows a
reflection, reversing both the azimuth offsets and the tangents. -/
def NormalFour (T : Fin 4 → Tri) : Prop :=
  ∃ (i j k l : Fin 4) (φ s : ℝ),
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ (s = 1 ∨ s = -1) ∧
    Chart (T i) φ 0 (s * (1 / 2 - FourLocal.q)) ∧
    Chart (T j) (φ + s * (π / 3)) (-FourLocal.u) (s * (1 / 2 - FourLocal.pStar)) ∧
    Chart (T k) (φ + s * (2 * π / 3)) (-FourLocal.t) 0 ∧
    Chart (T l) (φ + s * π) 0 (s * (FourLocal.q - 1 / 2))

open Rigid

private theorem labelsFour {i j k l : Fin 4}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l := by
  let f : Fin 4 → Fin 4 := ![i, j, k, l]
  have inj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (ij h).elim | exact (ik h).elim | exact (il h).elim
            | exact (jk h).elim | exact (jl h).elim | exact (kl h).elim
            | exact (ij h.symm).elim | exact (ik h.symm).elim | exact (il h.symm).elim
            | exact (jk h.symm).elim | exact (jl h.symm).elim | exact (kl h.symm).elim
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), rfl, rfl, rfl, rfl⟩

/-- A single orthogonal map takes the four filled triangles of either
normal form to the other, in the order D, B, A, C. -/
theorem NormalFour.congruent {T U : Fin 4 → Tri} (ht : NormalFour T) (hu : NormalFour U) :
    ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin 4)), g 0 = 0 ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) := by
  obtain ⟨i, j, k, l, φ, s, ij, ik, il, jk, jl, kl, hs, d, b, a, c⟩ := ht
  obtain ⟨i', j', k', l', ψ, r, ij', ik', il', jk', jl', kl', hr, d', b', a', c'⟩ := hu
  obtain ⟨p, pi0, pi1, pi2, pi3⟩ := labelsFour ij ik il jk jl kl
  obtain ⟨q, qi0, qi1, qi2, qi3⟩ := labelsFour ij' ik' il' jk' jl' kl'
  have pair : ∀ m x, ClosedTri (T (p m)) x ↔
      ClosedTri (U (q m)) (motion φ ψ s r hs hr x) := by
    intro m x
    fin_cases m
    · change ClosedTri (T (p 0)) x ↔ ClosedTri (U (q 0)) _
      rw [pi0, qi0]
      apply match_chart (α := 0) (A := 0) (z := 1 / 2 - FourLocal.q) hs hr
      · simpa using d
      · simpa using d'
    · change ClosedTri (T (p 1)) x ↔ ClosedTri (U (q 1)) _
      rw [pi1, qi1]
      exact match_chart hs hr b b' x
    · change ClosedTri (T (p 2)) x ↔ ClosedTri (U (q 2)) _
      rw [pi2, qi2]
      apply match_chart (α := 2 * π / 3) (A := -FourLocal.t) (z := 0) hs hr
      · simpa using a
      · simpa using a'
    · change ClosedTri (T (p 3)) x ↔ ClosedTri (U (q 3)) _
      rw [pi3, qi3]
      exact match_chart hs hr c c' x
  refine ⟨motion φ ψ s r hs hr, p.symm.trans q, motion_zero hs hr, motion_d2 hs hr, ?_⟩
  intro m x
  have h := pair (p.symm m) x
  rw [p.apply_symm_apply] at h
  exact h

/-- Once the four-triangle normal form holds at the origin, optimal
packings with any two given centers are congruent, with centers matched. -/
theorem rigid_four_of_normal (hn : ∀ T : Fin 4 → Tri, Packing T R₄ → NormalFour T)
    {T U : Fin 4 → Tri} {c d : Point} (ht : PackingAt T c R₄) (hu : PackingAt U d R₄) :
    ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin 4)), g c = d ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) := by
  obtain ⟨g, σ, hzero, hdist, htri⟩ :=
    (hn _ (centered_packing_of_pos (by decide) ht)).congruent
      (hn _ (centered_packing_of_pos (by decide) hu))
  refine ⟨moveCenters c d g, σ, ?_, moveCenters_d2 c d g hdist, ?_⟩
  · change g (c - c) + d = d
    rw [sub_self, hzero, zero_add]
  · intro i x
    exact moveCenters_closed (htri i) x

end TrianglePacking
