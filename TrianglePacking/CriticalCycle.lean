import TrianglePacking.CriticalLast

/-! # Which cyclic orders survive at the critical radius?
The strict large-gap cutoff leaves the 120° endpoint in the arrow case.
The two-step equality path pins down the other two gaps. -/
namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle (Normal)

variable {a b c d : Normal} {α β γ δ : ℝ}

private theorem rightAway (h : Pair a b α) (large : 120 < α)
    (hi : u ≤ a.x) (lo : b.x ≤ u) (j : Arrow true b d γ) : 140 < α := by
  by_contra! le
  rcases h.far large (by linarith) with z | z
  · linarith only [z.long40 le j.side, a.upper, j.tail]
  · exact lo.not_gt (z.high le hi)

private theorem leftAway (h : Pair a b α) (large : 120 < α)
    (lo : a.x ≤ u) (hi : u ≤ b.x) (i : Arrow false a c β) : 140 < α := by
  by_contra! le
  rcases h.far large (by linarith) with z | z
  · exact lo.not_gt (z.high le hi)
  · linarith only [z.long40 le i.side, b.upper, i.tail]

structure Ring (a b c d : Normal) (α β γ δ : ℝ) : Prop where
  total : α+β+γ+δ = 360
  ab : Pair a b α
  bc : Pair b c β
  cd : Pair c d γ
  da : Pair d a δ
  ac : Pair a c (α+β)
  bd : Pair b d (β+γ)
  ca : Pair c a (γ+δ)
  db : Pair d b (δ+α)

namespace Ring

theorem rotate (h : Ring a b c d α β γ δ) : Ring b c d a β γ δ α :=
  ⟨by linarith only [h.total],h.bc,h.cd,h.da,h.ab,h.bd,h.ca,h.db,h.ac⟩

theorem allSmall (h : Ring a b c d α β γ δ)
    (a₁ : α ≤ 120) (a₂ : β ≤ 120) (a₃ : γ ≤ 120) (a₄ : δ ≤ 120) : False := by
  rcases h.ab.close a₁ with ab | ba
  · rcases h.da.close a₄ with da | ad
    · rcases h.cd.close a₃ with cd | dc
      · exact noTriple cd da ab
      · exact noFork da dc
    · exact noFork ab ad
  · rcases h.bc.close a₂ with bc | cb
    · exact noFork bc ba
    · rcases h.cd.close a₃ with cd | dc
      · exact noFork cd cb
      · exact noTriple dc cb ba

theorem oneLarge (h : Ring a b c d α β γ δ)
    (a₁ : α ≤ 120) (a₂ : β ≤ 120) (a₃ : γ ≤ 120) (a₄ : 120 < δ) :
    Pattern true a b c d α β γ ∨ Pattern false d c b a γ β α := by
  rcases h.ab.close a₁ with ab | ba
  · rcases h.bc.close a₂ with bc | cb
    · rcases h.cd.close a₃ with cd | dc
      · exact (noTriple ab bc cd).elim
      · exact Or.inl (forcePattern ab bc dc h.total (h.da.bothAway a₄ dc ab) h.cd.gap
          (Or.inl h.bd) (by linarith only [h.da.displacement a₄ dc ab]))
    · rcases h.cd.close a₃ with cd | dc
      · exact (noFork cd cb).elim
      · have diag := h.ac
        rw [add_comm α β] at diag
        exact Or.inr (forcePattern dc cb ab (by linarith only [h.total])
          (h.da.bothAway a₄ dc ab) h.ab.gap (Or.inr diag) (h.da.displacement a₄ dc ab))
  · rcases h.bc.close a₂ with bc | cb
    · exact (noFork bc ba).elim
    · rcases h.cd.close a₃ with cd | dc
      · exact (noFork cd cb).elim
      · exact (noTriple dc cb ba).elim

private theorem low_heads {s : Bool} (e : Arrow s a b α)
    (lo : 96 < α) (hi : α < 120) (le : b.x ≤ u) : False := by
  rcases (e.bottom (le_antisymm le e.above)).2.2 with eq | eq <;> linarith only [eq,lo,hi]

theorem adjacentLarge (h : Ring a b c d α β γ δ)
    (a₃ : 120 < γ) (a₄ : 120 < δ) : False := by
  have sum : α + β < 120 := by linarith only [a₃,a₄,h.total]
  have sa : α < 72 := by linarith only [sum,h.bc.gap]
  have sb : β < 72 := by linarith only [sum,h.ab.gap]
  rcases h.ab.close (by linarith) with ab | ba <;>
    rcases h.bc.close (by linarith) with bc | cb
  · rcases (path ab bc).2 with high | eq
    · linarith only [sum,high]
    · linarith only [sum,eq.1,eq.2.1]
  · have lo : 96 < α + β := by linarith only [h.ab.gap,h.bc.gap]
    rcases h.ac.close sum.le with ac | ca
    · exact low_heads ac lo sum (cb.low (by linarith))
    · exact low_heads ca lo sum (ab.low (by linarith))
  · exact noFork bc ba
  · rcases (path cb ba).2 with high | eq
    · linarith only [sum,high]
    · linarith only [sum,eq.1,eq.2.1]

theorem oppositeLarge (h : Ring a b c d α β γ δ)
    (a₂ : 120 < β) (a₄ : 120 < δ) : False := by
  have sa : α < 72 := by linarith only [a₂,a₄,h.total,h.cd.gap]
  have sc : γ < 72 := by linarith only [a₂,a₄,h.total,h.ab.gap]
  rcases h.ab.close (by linarith) with ab | ba <;>
    rcases h.cd.close (by linarith) with cd | dc
  · have r := rightAway h.bc a₂ ab.above (cd.low (by linarith)) cd
    have l := rightAway h.da a₄ cd.above (ab.low (by linarith)) ab
    linarith only [h.total,h.ab.gap,h.cd.gap,r,l]
  · linarith only [h.total,h.ab.gap,h.cd.gap,a₂,h.da.bothAway a₄ dc ab]
  · linarith only [h.total,h.ab.gap,h.cd.gap,a₄,h.bc.bothAway a₂ ba cd]
  · have r := leftAway h.bc a₂ (ba.low (by linarith)) dc.above ba
    have l := leftAway h.da a₄ (dc.low (by linarith)) ba.above dc
    linarith only [h.total,h.ab.gap,h.cd.gap,r,l]

theorem lastLarge (h : Ring a b c d α β γ δ) (a₄ : 120 < δ) :
    Pattern true a b c d α β γ ∨ Pattern false d c b a γ β α := by
  rcases le_or_gt α 120 with a₁ | a₁
  · rcases le_or_gt β 120 with a₂ | a₂
    · rcases le_or_gt γ 120 with a₃ | a₃
      · exact h.oneLarge a₁ a₂ a₃ a₄
      · exact (h.adjacentLarge a₃ a₄).elim
    · exact (h.oppositeLarge a₂ a₄).elim
  · exact (h.rotate.adjacentLarge a₄ a₁).elim

end Ring
end TrianglePacking.FourLocal.Rigid
