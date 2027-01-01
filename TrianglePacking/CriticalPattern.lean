import TrianglePacking.Critical

/-! # The short-gap equality pattern in cyclic order -/

namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle

/-- The three consecutive gaps and all normal data of the equality case.
The balanced triangle at depth t may use either orientation tag. -/
def Pattern (s : Bool) (a b c d : Normal) (α β γ : ℝ) : Prop :=
  α = 60 ∧ β = 60 ∧ γ = 60 ∧ a.x = 0 ∧ b.x = u ∧ c.x = t ∧ d.x = 0 ∧
  a.p = q ∧ b.p = pStar ∧ c.p = 1 / 2 ∧ d.p = q ∧
  a.ccw = s ∧ b.ccw = s ∧ d.ccw = (!s)

end TrianglePacking.FourLocal.Rigid
