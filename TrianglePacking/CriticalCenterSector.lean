import TrianglePacking.CriticalPath

/-!
# Three exterior normals around a central triangle at the minimum radius

The extreme normals have positive depth. For a directed path this rules
out its equality case. At a peak it forces the span strictly above 120°,
where the principal-side estimate applies.
-/

noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle (Normal Flank Test)

structure CenterSector (a b c : Normal) (α β e₁ e₂ A B C : ℝ) : Prop where
  span : α + β = 120 + e₁ + e₂
  sum : A + B + C = H
  left : Flank true a e₁ A C
  right : Flank false c e₂ B C
  ab : Pair a b α
  bc : Pair b c β
  ac : Pair a c (α + β)
  first : (H-B)^2 + (1/2-(A+B/2)/H)^2 ≤ R₄^2
  second : (H-A)^2 + (1/2-(B+A/2)/H)^2 ≤ R₄^2

variable {a b c : Normal} {α β γ e₁ e₂ A B C : ℝ} {s : Bool}

private theorem centerCorner (hB : 0 < B)
    (bound : (H-B)^2 + (1/2-(A+B/2)/H)^2 ≤ R₄^2) : u - 214/100*B ≤ A := by
  let P := (A+B/2)/H
  have support : -B/2 + H*P ≤ A := by
    unfold P
    rw [mul_comm H, div_mul_cancel₀ _ H_pos.ne']
    linarith
  have edge : H * (-B) ≤ (1 / 2 - q) * (P - q) := by
    change (H-B)^2 + (1/2-P)^2 ≤ R₄^2 at bound
    linarith only [bound, radius0, sq_nonneg B, sq_nonneg (P-q)]
  have hp : q - 1.89 * B ≤ P := by
    by_contra! bad
    linarith only [edge, mul_lt_mul_of_pos_left bad
        (show 0 < 1 / 2 - q by linarith [q_bounds.2]),
      mul_nonneg (show 0 ≤ 1.89 * (1 / 2 - q) - H by
        linarith [H_bounds.2, q_bounds.2]) hB.le]
  unfold u
  linarith only [support, mul_le_mul_of_nonneg_left hp H_pos.le,
    mul_le_mul_of_nonneg_right H_bounds.2.le hB.le, hB]

private theorem centerTest (test : Test u s a c γ) (le : γ ≤ 140)
    (lo : a.x ≤ u) (pos : 0 < c.x)
    (dev : γ - 120 ≤ 78 * (a.x - A + (c.x - B)))
    (near : B ≤ c.x) (tan : u - 214 / 100 * B ≤ A) : False := by
  have low : c.x < u := lt_of_not_ge (fun ge => (test.high le ge).not_ge lo)
  have tight : γ - 120 ≤ 78 * (214 / 100) * c.x := by
    linarith only [lo, dev, near, tan]
  linarith only [lo, pos, tight, test.angular le low]

private theorem CenterSector.noPeak (h : CenterSector a b c α β e₁ e₂ A B C)
    (ab : Arrow true a b α) (cb : Arrow false c b β) : False := by
  have l8 := h.left.shallow ab.side ab.tail
  have r8 := h.right.shallow cb.side cb.tail
  have low : α + β ≤ 133 → a.x ≤ u ∧ c.x ≤ u := by
    intro small
    exact ⟨ab.low (by linarith only [small,h.bc.gap]),
      cb.low (by linarith only [small,h.ab.gap])⟩
  have wide : 120 < α + β := by
    by_contra! small
    obtain ⟨l,r⟩ := low (by linarith only [small])
    rcases h.ac.close small with ac | ca
    · linarith only [r,ac.rise,h.left.positive]
    · linarith only [l,ca.rise,h.right.positive]
  have lm : -8 < e₁ := by linarith only [h.span,wide,r8]
  have rm : -8 < e₂ := by linarith only [h.span,wide,l8]
  have la := h.left.near lm l8
  have rb := h.right.near rm r8
  have big : 75 / 100 < C := by
    linarith only [h.sum,H_bounds.1,ab.tail,cb.tail,la,rb]
  have dev : α + β - 120 ≤ 78 * (a.x - A + (c.x - B)) := by
    linarith only [h.span,h.left.tight ab.side lm l8 big,h.right.tight cb.side rm r8 big]
  have narrow : α + β < 129 := by
    linarith only [dev,ab.tail,cb.tail,h.left.support,h.right.support]
  obtain ⟨l,r⟩ := low (by linarith only [narrow])
  rcases h.ac.far wide (by linarith only [narrow]) with test | test
  · exact centerTest test (by linarith only [narrow]) l h.right.positive
      dev rb (centerCorner h.right.support h.first)
  · exact centerTest test (by linarith only [narrow]) r h.left.positive
      (by linarith only [dev] : α + β - 120 ≤ 78 * (c.x - B + (a.x - A)))
      la (centerCorner h.left.support h.second)

private theorem positivePath (ab : Arrow s a b α) (bc : Arrow s b c β) (ha : 0 < a.x) :
    a.x < 2 / 100 ∧ 143 < α + β := by
  obtain ⟨start,long | eq⟩ := path ab bc
  · exact ⟨start,long⟩
  · exact (ha.ne' eq.2.2.1).elim

/-- A central triangle is impossible, including at the critical radius. -/
theorem CenterSector.excluded (h : CenterSector a b c α β e₁ e₂ A B C) : False := by
  have span : α + β < 158 := by linarith only [h.span,h.left.coarse,h.right.coarse]
  have sa : α ≤ 120 := by linarith only [span,h.bc.gap]
  have sb : β ≤ 120 := by linarith only [span,h.ab.gap]
  rcases h.ab.close sa with ab | ba <;> rcases h.bc.close sb with bc | cb
  · obtain ⟨start,length⟩ := positivePath ab bc h.left.positive
    linarith only [h.span,length,h.left.initial ab.side start,h.right.coarse]
  · exact h.noPeak ab cb
  · exact noFork bc ba
  · obtain ⟨start,length⟩ := positivePath cb ba h.right.positive
    linarith only [h.span,length,h.right.initial cb.side start,h.left.coarse]

end TrianglePacking.FourLocal.Rigid
