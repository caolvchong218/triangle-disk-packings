import TrianglePacking.RigidFourMotion
import TrianglePacking.CriticalPattern

/-! # From the cyclic equality pattern to the Cartesian side charts -/

namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle Charts ThreeLower Real

/-- Labelled Cartesian placement with lifted inward-normal angles in degrees. -/
def Placed (T : Fin 4 → Tri) (a b c d : Normal) (α β γ δ : ℝ) : Prop :=
  ∃ (i j k l : Fin 4) (A B C D : ℝ),
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    Exterior (T i) 0 (toPose a A) ∧ Exterior (T j) 0 (toPose b B) ∧
    Exterior (T k) 0 (toPose c C) ∧ Exterior (T l) 0 (toPose d D) ∧
    B - A = α ∧ C - B = β ∧ D - C = γ ∧ A + 360 - D = δ

variable {T : Fin 4 → Tri} {a b c d : Normal} {α β γ δ : ℝ}

/-- Shift the first lift by one turn to make it the final lift. -/
theorem Placed.rotate (h : Placed T a b c d α β γ δ) : Placed T b c d a β γ δ α := by
  obtain ⟨i, j, k, l, A, B, C, D, ij, ik, il, jk, jl, kl, ha, hb, hc, hd, ab, bc, cd, da⟩ := h
  refine ⟨j, k, l, i, B, C, D, A + 360, jk, jl, ij.symm, kl, ik.symm, il.symm,
    hb, hc, hd, ?_, bc, cd, da, by linarith only [ab]⟩
  simp only [Exterior, toPose] at ha ⊢
  apply ha.replaceAngle
  rw [show 0 + rad (A + 360) + π = 0 + rad A + π + 2 * π by unfold rad; ring]
  simp only [normal, cos_add_two_pi, sin_add_two_pi]

private theorem angle_step {A B : ℝ} (h : B - A = 60) :
    rad B + π = rad A + π + π / 3 := by
  rw [show B = A + 60 by linarith]
  unfold rad
  ring

/-- Reverse the order of the labels in the clockwise case. The reversal
changes the signs of both the angular offsets and tangential coordinates. -/
theorem Placed.finish (h : Placed T a b c d α β γ δ)
    (pat : Pattern true a b c d α β γ ∨ Pattern false d c b a γ β α) : NormalFour T := by
  obtain ⟨i, j, k, l, A, B, C, D, ij, ik, il, jk, jl, kl, ha, hb, hc, hd, ab, bc, cd, _⟩ := h
  rcases pat with forward | backward
  · obtain ⟨hα, hβ, hγ, ax, bx, cx, dx, ap, bp, cp, dp, atag, btag, dtag⟩ := forward
    have hB := angle_step (ab.trans hα)
    have hC : rad C + π = rad A + π + 2 * π / 3 := by
      linarith only [hB, angle_step (bc.trans hβ)]
    have hD : rad D + π = rad A + π + π := by
      linarith only [hC, angle_step (cd.trans hγ)]
    refine ⟨i, j, k, l, rad A + π, 1, ij, ik, il, jk, jl, kl, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · simpa [Exterior, toPose, ax, ap, atag] using ha
    · simpa [Exterior, toPose, bx, bp, btag, hB] using hb
    · simpa [Exterior, toPose, cx, cp, hC] using hc
    · simpa [Exterior, toPose, dx, dp, dtag, hD] using hd
  · obtain ⟨hγ, hβ, hα, dx, cx, bx, ax, dp, cp, bp, ap, dtag, ctag, atag⟩ := backward
    have hC : rad C + π = rad D + π + -(π / 3) := by
      linarith only [angle_step (cd.trans hγ)]
    have hB : rad B + π = rad D + π + -(2 * π / 3) := by
      linarith only [hC, angle_step (bc.trans hβ)]
    have hA : rad A + π = rad D + π + -π := by
      linarith only [hB, angle_step (ab.trans hα)]
    refine ⟨l, k, j, i, rad D + π, -1, kl.symm, jl.symm, il.symm, jk.symm, ik.symm, ij.symm,
      Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · simpa [Exterior, toPose, dx, dp, dtag] using hd
    · simpa [Exterior, toPose, cx, cp, ctag, hC] using hc
    · simpa [Exterior, toPose, bx, bp, hB] using hb
    · simpa [Exterior, toPose, ax, ap, atag, hA] using ha

end TrianglePacking.FourLocal.Rigid
