import TrianglePacking.Critical

/-! # Equality in a path of two short gaps -/
namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle
variable {a b c d : Normal} {α β γ : ℝ} {s : Bool}

theorem Arrow.above (h : Arrow s a b α) : u ≤ b.x := by
  linarith only [h.rise,a.nonneg]

theorem noFork (h : Arrow true a b α) (k : Arrow false a c β) : False :=
  Bool.noConfusion (h.side.1.symm.trans k.side.1)

theorem noTriple (h : Arrow s a b α) (k : Arrow s b c β) (l : Arrow s c d γ) : False := by
  linarith only [h.above,k.rise,l.tail,u_bounds.1]

theorem path (h : Arrow s a b α) (k : Arrow s b c β) :
    a.x < 2 / 100 ∧ (143 < α + β ∨ (α = 60 ∧ β = 60 ∧ a.x = 0 ∧ b.x = u ∧
      c.x = t ∧ a.p = q ∧ b.p = pStar ∧ c.p = 1/2)) := by
  have first : 58 < α := by
    by_contra! small
    rcases h.near small k.side with p | p <;> linarith only [p,k.tail,u_bounds.1]
  refine ⟨by linarith only [h.rise,k.tail,u_bounds.1],?_⟩
  rcases le_or_gt β 85 with small | big
  · obtain ⟨xb,pb,xc,pc,g⟩ := k.peak small h.above
    obtain ⟨xa,pa,ga⟩ := h.bottom xb
    rcases ga with v | v
    · exact Or.inr ⟨v,g,xa,xb,xc,pa,pb,pc⟩
    · exact Or.inl (by linarith only [v,g])
  · exact Or.inl (by linarith only [first,big])

end TrianglePacking.FourLocal.Rigid
