import TrianglePacking.CriticalPath
import TrianglePacking.CriticalPattern

/-! # Forcing the fourth normal

The diagonal and the nearly antipodal pair impose opposite bounds on
the deviation. All angles in this file are in degrees. -/
namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle (Normal Long Test)

variable {a b c d : Normal} {α β γ δ : ℝ} {s : Bool}

private theorem head_eq (edge : Arrow s d b γ) (xb : b.x = u) (lo : 108 < γ) :
    γ = 120 ∧ d.x = 0 ∧ d.p = q := by
  obtain ⟨h,k,g⟩ := edge.bottom xb
  exact ⟨g.resolve_left (by linarith),h,k⟩

private theorem head_test (test : Test u s b d γ) (xb : b.x = u) (hi : γ ≤ 140) :
    1.12*d.x ≤ 0.003*(γ-120) := by
  have lt : d.x < u := lt_of_not_ge (fun bad => (test.high hi bad).ne xb.symm)
  linarith only [xb,test.angular hi lt]

private theorem diagonal (pair : Pair b d γ ∨ Pair d b γ) (xb : b.x = u)
    (xd : d.x ≤ u) (lo : 108 < γ) (hi : γ ≤ 140) :
    120 ≤ γ ∧ 1.12*d.x ≤ 0.003*(γ-120) ∧ (γ = 120 → d.p = q) := by
  rcases le_or_gt γ 120 with small | big
  · have tail (dir : Bool) (e : Arrow dir b d γ) : False := by
      linarith only [e.rise,xd,xb,u_bounds.1]
    have h : γ = 120 ∧ d.x = 0 ∧ d.p = q := by
      rcases pair with p | p
      · exact head_eq ((p.close small).resolve_left (tail true)) xb lo
      · exact head_eq ((p.close small).resolve_right (tail false)) xb lo
    exact ⟨h.1.ge,by linarith only [h.1,h.2.1],fun _ => h.2.2⟩
  · refine ⟨big.le,?_,fun e => (big.ne e.symm).elim⟩
    have away (dir : Bool) (z : Test u dir d b γ) : False :=
      (z.high hi xb.ge).not_ge xd
    rcases pair with p | p
    · exact head_test ((p.far big (by linarith)).resolve_right (away false)) xb hi
    · exact head_test ((p.far big (by linarith)).resolve_left (away true)) xb hi

theorem Pair.bothAway (h : Pair a b α) (large : 120 < α)
    (i : Arrow false a c β) (j : Arrow true b d γ) : 170 < α := by
  by_contra! le
  rcases h.far large le with z | z
  · linarith only [z.long10 j.side,i.tail,j.tail]
  · linarith only [z.long10 i.side,i.tail,j.tail]

theorem Pair.displacement (h : Pair a b α) (large : 120 < α)
    (i : Arrow false a c β) (j : Arrow true b d γ) : 0.008*(180-α) ≤ a.x+b.x := by
  rcases le_or_gt α 180 with sm | big
  · exact h.opposite large sm i.side j.side
  · linarith only [big,a.nonneg,b.nonneg]

/-- Order a,b,c,d along the path, in either orientation. At the minimum
the last arc is a half-turn. No sign of the remaining tilt is assumed. -/
theorem forcePattern (ab : Arrow s a b α) (bc : Arrow s b c β) (dc : Arrow (!s) d c γ)
    (total : α + β + γ + δ = 360) (lg : 170 < δ) (gap : 48 < γ)
    (bd : Pair b d (β+γ) ∨ Pair d b (β+γ))
    (disp : 0.008*(180-δ) ≤ a.x+d.x) :
    Pattern s a b c d α β γ := by
  obtain ⟨ea,eb,xa,xb,xc,pa,pb,pc⟩ :=
    (path ab bc).2.resolve_left (by linarith only [total,lg,gap])
  have xd := dc.low (by linarith only [total,lg,ea,eb])
  obtain ⟨lo,slope,hp⟩ := diagonal bd xb xd (by linarith only [eb,gap])
    (by linarith only [total,lg,ea])
  have eg : γ = 60 := by linarith only [disp,total,xa,ea,eb,slope,lo]
  have zx : d.x = 0 := by linarith only [slope,eg,eb,d.nonneg]
  exact ⟨ea,eb,eg,xa,xb,xc,zx,pa,pb,pc,hp (by linarith only [eb,eg]),
    ab.side.1,bc.side.1,dc.side.1⟩

end TrianglePacking.FourLocal.Rigid
