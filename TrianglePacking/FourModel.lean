import TrianglePacking.FourPairs
import TrianglePacking.FourFlank

/-! Necessary projection data for the case of three exterior triangles
and one central triangle, and a lower bound for the combined relaxation. -/
noncomputable section
namespace TrianglePacking.FourLocal
open TrianglePacking.Cycle

/-- The two endpoint deviations are measured outwards from the sector of
the first two central normals. Only two central vertices are used. -/
structure CentralData (r : ℝ) where
  a : Normal
  b : Normal
  c : Normal
  α : ℝ
  β : ℝ
  e₁ : ℝ
  e₂ : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  ha : Bound r a
  hb : Bound r b
  hc : Bound r c
  span : α + β = 120 + e₁ + e₂
  sum : A + B + C = H
  left : RawFlank true a e₁ A C
  right : RawFlank false c e₂ B C
  ab : Arc a b α
  bc : Arc b c β
  ac : Arc a c (α+β)
  first : (H-B)^2 + (1/2-(A+B/2)/H)^2 ≤ r^2
  second : (H-A)^2 + (1/2-(B+A/2)/H)^2 ≤ r^2

variable {r : ℝ}

private theorem corner {A B : ℝ} (hB : 0 < B)
    (bound : (H-B)^2 + (1/2-(A+B/2)/H)^2 ≤ r^2) (small : r^2 < R₄^2) :
    u - 214/100*B ≤ A := by
  have hs : -B/2 + H*((A+B/2)/H) ≤ A := by
    rw [mul_comm H, div_mul_cancel₀ _ H_pos.ne']
    linarith
  linarith only [interiorTangent hB.le (bound.trans_lt small) hs]

theorem CentralData.excluded (h : CentralData r) (small : r^2 < R₄^2) : False := by
  have a := h.ha.frame small
  have b := h.hb.frame small
  have c := h.hc.frame small
  have hsec : Sector u h.a h.b h.c h.α h.β h.e₁ h.e₂ h.A h.B h.C :=
    ⟨h.span, by linarith only [h.sum,H_bounds.1], h.left.flank a, h.right.flank c,
      h.ab.pair a b, h.bc.pair b c, h.ac.pair a c,
      fun _ => corner h.right.support h.first small,
      fun _ => corner h.left.support h.second small⟩
  exact noThreeAroundInterior (by linarith only [u_bounds.1]) hsec

/-- A necessary-condition relaxation. Depth ≥ .115 is kept as its own
alternative to avoid imposing an artificial upper cutoff on the radius. -/
def Relaxed (r : ℝ) : Prop :=
  0 ≤ r ∧ (H + 0.115 ≤ r ∨ Nonempty (RingData r) ∨ Nonempty (CentralData r))

theorem lowerFourRelaxed (h : Relaxed r) : R₄ ≤ r := by
  have eq : R₄ = H + t := by unfold R₄ t; ring
  by_contra! small
  have h₀ := h.1
  have hs : r^2 < R₄^2 := by
    nlinarith only [mul_pos (sub_pos.mpr small) (show 0 < R₄+r by linarith)]
  rcases h.2 with high | ringdata | central
  · linarith only [eq,t_bounds.2,high,small]
  · exact (Classical.choice ringdata).excluded hs
  · exact (Classical.choice central).excluded hs

end TrianglePacking.FourLocal
