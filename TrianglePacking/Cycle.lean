import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local support inequalities imply the two combinatorial contradictions

These theorems take the geometric estimates of §§3–5 of the four-triangle
manuscript as *hypotheses*. No connection to plane triangles is assumed
implicitly. All angle variables here are in degrees. The last estimates have
been weakened using 1/60 < π/180 < 1/50 to keep this interface linear.

The order on a displayed arc is counterclockwise. A direction of `true`
means counterclockwise and `false` means clockwise.
-/

namespace TrianglePacking.Cycle

/-- A principal normal with depth `x`, shorter tangent length `p`, and
`ccw = true` if that endpoint lies in the negative tangent direction.
Either tag is allowed on a tie. Only the indicated bounds are used. -/
structure Normal where
  x : ℝ
  p : ℝ
  ccw : Bool
  nonneg : 0 ≤ x
  upper : x < 115 / 1000

/-- The longer endpoint lies on the side of the indicated turn. -/
def Long (v : Normal) (turn : Bool) : Prop :=
  v.ccw = turn ∧ v.p < 165 / 1000

/-- A short gap gives a directed separation estimate. For a gap of at most
58°, the two lower bounds on the head depth come from testing the apex,
or the long endpoint with a deviation of at least 2°, respectively.
We use sin 2° > 34/1000. -/
structure Arrow (u : ℝ) (turn : Bool) (v w : Normal) (g : ℝ) : Prop where
  side : Long v turn
  tail : v.x < 56 / 1000
  rise : u + 112 / 100 * v.x < w.x
  low : g ≤ 85 → v.x < u
  near : g ≤ 58 → Long w turn →
    68 / 1000 < w.x ∨ u + (835 / 1000) * (34 / 1000) < w.x

/-- A principal separating side supplied by `owner`, for 120° ≤ g ≤ 170°.
The flag `turn` is the direction **away** from this gap at the target.
The sine bounds are sin 10° > 17/100 and sin 40° > 64/100.
The final estimate uses a support variation of at most 0.15 per radian,
hence the upper coefficient 0.003 when the angle is given in degrees. -/
structure Test (u : ℝ) (turn : Bool) (owner target : Normal) (g : ℝ) : Prop where
  endpoint : g = 120 → u < owner.x
  long10 : Long target turn → 835 / 1000 * (17 / 100) ≤ owner.x + target.x
  long40 : g ≤ 140 → Long target turn → 835 / 1000 * (64 / 100) ≤ owner.x + target.x
  high : g ≤ 140 → u ≤ target.x → u < owner.x
  angular : g ≤ 140 → target.x < u →
    u + 112 / 100 * target.x - 3 / 1000 * (g - 120) ≤ owner.x

/-- Necessary conditions on a counterclockwise arc from v to w. Arcs
over 170° require only the minimum gap. This deliberately weakens the
geometric conditions when the complementary arc would be shorter. -/
structure Pair (u : ℝ) (v w : Normal) (g : ℝ) : Prop where
  gap : 48 < g
  close : g < 120 → Arrow u true v w g ∨ Arrow u false w v g
  far : 120 ≤ g → g ≤ 170 → Test u true v w g ∨ Test u false w v g

variable {u α β γ δ : ℝ} {a b c d : Normal} {s : Bool}

theorem Arrow.above (h : Arrow u s a b α) : u < b.x := by
  linarith only [h.rise, a.nonneg]

theorem noFork (h : Arrow u true a b α) (k : Arrow u false a c β) : False := by
  exact Bool.noConfusion (h.side.1.symm.trans k.side.1)

/-- The boundary g = 120° requires a separate test. -/
theorem Pair.oneAbove (h : Pair u a b α) (hα : α ≤ 120) : u < a.x ∨ u < b.x := by
  rcases lt_or_eq_of_le hα with lt | eq
  · rcases h.close lt with p | p
    · exact Or.inr p.above
    · exact Or.inl p.above
  · rcases h.far (by linarith) (by linarith) with t | t
    · exact Or.inl (t.endpoint eq)
    · exact Or.inr (t.endpoint eq)

/-- Both the initial depth and the span are derived from the two arrows. -/
theorem path (hu : 3466 / 100000 < u) (h : Arrow u s a b α)
    (k : Arrow u s b c β) : a.x < 2 / 100 ∧ 143 < α + β := by
  have first : 58 < α := by
    by_contra! small
    rcases h.near small k.side with t | t <;> linarith only [t, k.tail, hu]
  have second : 85 < β := by
    by_contra! small
    exact (not_lt_of_ge h.above.le) (k.low small)
  constructor
  · linarith only [h.rise, k.tail, hu]
  · linarith only [first, second]

theorem noTriple (hu : 3466 / 100000 < u) (h : Arrow u s a b α)
    (k : Arrow u s b c β) (l : Arrow u s c d γ) : False := by
  linarith only [hu, h.above, k.rise, l.tail]

/-- If both endpoints shoot away, a large gap exceeds 170°. -/
theorem Pair.bothAway (h : Pair u a b α) (large : 120 ≤ α)
    (i : Arrow u false a c β) (j : Arrow u true b d γ) : 170 < α := by
  by_contra! le
  rcases h.far large le with t | t
  · linarith only [t.long10 j.side, i.tail, j.tail]
  · linarith only [t.long10 i.side, i.tail, j.tail]

/-- An endpoint below u that shoots away from a high endpoint forces 140°. -/
theorem Pair.rightAway (h : Pair u a b α) (large : 120 ≤ α)
    (hi : u < a.x) (lo : b.x < u) (j : Arrow u true b d γ) : 140 < α := by
  by_contra! le
  rcases h.far large (by linarith) with t | t
  · linarith only [t.long40 le j.side, a.upper, j.tail]
  · exact (not_lt_of_ge lo.le) (t.high le hi.le)

theorem Pair.leftAway (h : Pair u a b α) (large : 120 ≤ α)
    (lo : a.x < u) (hi : u < b.x) (i : Arrow u false a c β) : 140 < α := by
  by_contra! le
  rcases h.far large (by linarith) with t | t
  · exact (not_lt_of_ge lo.le) (t.high le hi.le)
  · linarith only [t.long40 le i.side, b.upper, i.tail]


/-- Four successive arcs, plus the two diagonals read in both directions.
For a diagonal we will only need the conclusion of `Pair.oneAbove`. -/
structure Four (u : ℝ) (a b c d : Normal) (α β γ δ : ℝ) : Prop where
  total : α + β + γ + δ = 360
  ab : Pair u a b α
  bc : Pair u b c β
  cd : Pair u c d γ
  da : Pair u d a δ
  ac : Pair u a c (α + β)
  bd : Pair u b d (β + γ)
  ca : Pair u c a (γ + δ)
  db : Pair u d b (δ + α)

namespace Four

theorem rotate (h : Four u a b c d α β γ δ) : Four u b c d a β γ δ α :=
  ⟨by linarith only [h.total], h.bc, h.cd, h.da, h.ab, h.bd, h.ca, h.db, h.ac⟩

theorem allSmall (h : Four u a b c d α β γ δ) (hu : 3466 / 100000 < u)
    (a₁ : α < 120) (a₂ : β < 120) (a₃ : γ < 120) (a₄ : δ < 120) : False := by
  rcases h.ab.close a₁ with ab | ba
  · rcases h.da.close a₄ with da | ad
    · rcases h.cd.close a₃ with cd | dc
      · exact noTriple hu cd da ab
      · exact noFork da dc
    · exact noFork ab ad
  · rcases h.bc.close a₂ with bc | cb
    · exact noFork bc ba
    · rcases h.cd.close a₃ with cd | dc
      · exact noFork cd cb
      · exact noTriple hu dc cb ba

/-- The one-large-gap case. The two admissible peak positions are handled
explicitly, in opposite directions. -/
theorem oneLarge (h : Four u a b c d α β γ δ) (hu : 3466 / 100000 < u)
    (a₁ : α < 120) (a₂ : β < 120) (a₃ : γ < 120) (a₄ : 120 ≤ δ) : False := by
  rcases h.ab.close a₁ with ab | ba
  · rcases h.bc.close a₂ with bc | cb
    · rcases h.cd.close a₃ with cd | dc
      · exact noTriple hu ab bc cd
      · linarith only [h.total, (path hu ab bc).2, h.cd.gap, h.da.bothAway a₄ dc ab]
    · rcases h.cd.close a₃ with cd | dc
      · exact noFork cd cb
      · linarith only [h.total, (path hu dc cb).2, h.ab.gap, h.da.bothAway a₄ dc ab]
  · rcases h.bc.close a₂ with bc | cb
    · exact noFork bc ba
    · rcases h.cd.close a₃ with cd | dc
      · exact noFork cd cb
      · exact noTriple hu dc cb ba

theorem adjacentLarge (h : Four u a b c d α β γ δ)
    (a₃ : 120 ≤ γ) (a₄ : 120 ≤ δ) : False := by
  have hsum : α + β ≤ 120 := by linarith only [a₃, a₄, h.total]
  have sa : α < 72 := by linarith only [hsum, h.bc.gap]
  have sb : β < 72 := by linarith only [hsum, h.ab.gap]
  rcases h.ab.close (by linarith) with ab | ba <;>
    rcases h.bc.close (by linarith) with bc | cb
  · linarith only [ab.above, bc.low (by linarith)]
  · rcases h.ac.oneAbove hsum with hi | hi
    · linarith only [hi, ab.low (by linarith)]
    · linarith only [hi, cb.low (by linarith)]
  · exact noFork bc ba
  · linarith only [cb.above, ba.low (by linarith)]

theorem oppositeLarge (h : Four u a b c d α β γ δ)
    (a₂ : 120 ≤ β) (a₄ : 120 ≤ δ) : False := by
  have sa : α < 72 := by linarith only [a₂, a₄, h.total, h.cd.gap]
  have sc : γ < 72 := by linarith only [a₂, a₄, h.total, h.ab.gap]
  rcases h.ab.close (by linarith) with ab | ba <;>
    rcases h.cd.close (by linarith) with cd | dc
  · have right := h.bc.rightAway a₂ ab.above (cd.low (by linarith)) cd
    have left := h.da.rightAway a₄ cd.above (ab.low (by linarith)) ab
    linarith only [h.total, h.ab.gap, h.cd.gap, right, left]
  · linarith only [h.total, h.ab.gap, h.cd.gap, a₂, h.da.bothAway a₄ dc ab]
  · linarith only [h.total, h.ab.gap, h.cd.gap, a₄, h.bc.bothAway a₂ ba cd]
  · have right := h.bc.leftAway a₂ (ba.low (by linarith)) dc.above ba
    have left := h.da.leftAway a₄ (dc.low (by linarith)) ba.above dc
    linarith only [h.total, h.ab.gap, h.cd.gap, right, left]

theorem lastLarge (h : Four u a b c d α β γ δ) (hu : 3466 / 100000 < u)
    (a₄ : 120 ≤ δ) : False := by
  rcases lt_or_ge α 120 with a₁ | a₁
  · rcases lt_or_ge β 120 with a₂ | a₂
    · rcases lt_or_ge γ 120 with a₃ | a₃
      · exact h.oneLarge hu a₁ a₂ a₃ a₄
      · exact h.adjacentLarge a₃ a₄
    · exact h.oppositeLarge a₂ a₄
  · exact h.rotate.adjacentLarge a₄ a₁

end Four

/-- Complete cyclic case split using only the stated pair constraints. -/
theorem noFourExterior (hu : 3466 / 100000 < u)
    (h : Four u a b c d α β γ δ) : False := by
  rcases lt_or_ge α 120 with a₁ | a₁
  · rcases lt_or_ge β 120 with a₂ | a₂
    · rcases lt_or_ge γ 120 with a₃ | a₃
      · rcases lt_or_ge δ 120 with a₄ | a₄
        · exact h.allSmall hu a₁ a₂ a₃ a₄
        · exact h.lastLarge hu a₄
      · exact h.rotate.rotate.rotate.lastLarge hu a₃
    · exact h.rotate.rotate.lastLarge hu a₂
  · exact h.rotate.lastLarge hu a₁


/-- A reflected extreme normal of the three in §5. The signed deviation
`e` is positive outside the 120° sector. The adjacent side support is `A`
and the largest side support is `C`. The turn points **into** the span.
The last field uses 1.3 radians ≤ 78 degrees, per unit of depth slack. -/
structure Flank (turn : Bool) (v : Normal) (e A C : ℝ) : Prop where
  positive : 0 < v.x
  support : 0 < A
  coarse : e < 19
  initial : Long v turn → v.x < 2 / 100 → e < 3
  shallow : Long v turn → v.x < 56 / 1000 → e < 8
  near : -8 < e → e < 8 → A ≤ v.x
  tight : Long v turn → -8 < e → e < 8 → 75 / 100 < C → e ≤ 78 * (v.x - A)

/-- Three exterior normals in their sector order, with supports A, B, C
of the triangle containing the center. The last two inequalities are
the tangent estimates for f(-B) and f(-A) when the argument is in range. -/
structure Sector (u : ℝ) (a b c : Normal) (α β e₁ e₂ A B C : ℝ) : Prop where
  span : α + β = 120 + e₁ + e₂
  sum : 866 / 1000 < A + B + C
  left : Flank true a e₁ A C
  right : Flank false c e₂ B C
  ab : Pair u a b α
  bc : Pair u b c β
  ac : Pair u a c (α + β)
  tanLeft : B ≤ u → u - 214 / 100 * B ≤ A
  tanRight : A ≤ u → u - 214 / 100 * A ≤ B

variable {e₁ e₂ A B C : ℝ}

/-- The last angular estimate contradicts the total deviation budget.
Both choices of the principal separator use this same calculation. -/
theorem Test.noSmallOwner (t : Test u s a c γ) (le : γ ≤ 140)
    (lo : a.x < u) (low : c.x < u) (pos : 0 < c.x)
    (dev : γ - 120 ≤ 78 * (a.x - A + (c.x - B)))
    (near : B ≤ c.x) (tan : u - 214 / 100 * B ≤ A) : False := by
  have tight : γ - 120 ≤ 78 * (214 / 100) * c.x := by
    linarith only [lo, dev, near, tan]
  linarith only [lo, pos, tight, t.angular le low]

theorem Sector.noPeak (h : Sector u a b c α β e₁ e₂ A B C)
    (ab : Arrow u true a b α) (cb : Arrow u false c b β) : False := by
  have l8 := h.left.shallow ab.side ab.tail
  have r8 := h.right.shallow cb.side cb.tail
  have low : α + β ≤ 133 → a.x < u ∧ c.x < u := by
    intro small
    exact ⟨ab.low (by linarith only [small, h.bc.gap]),
      cb.low (by linarith only [small, h.ab.gap])⟩
  have wide : 120 < α + β := by
    by_contra! small
    obtain ⟨l, r⟩ := low (by linarith only [small])
    rcases h.ac.oneAbove small with hi | hi <;> linarith only [l, r, hi]
  have lm : -8 < e₁ := by linarith only [h.span, wide, r8]
  have rm : -8 < e₂ := by linarith only [h.span, wide, l8]
  have la := h.left.near lm l8
  have rb := h.right.near rm r8
  have big : 75 / 100 < C := by
    linarith only [h.sum, ab.tail, cb.tail, la, rb]
  have dev : α + β - 120 ≤ 78 * (a.x - A + (c.x - B)) := by
    linarith only [h.span, h.left.tight ab.side lm l8 big, h.right.tight cb.side rm r8 big]
  have narrow : α + β < 129 := by
    linarith only [dev, ab.tail, cb.tail, h.left.support, h.right.support]
  obtain ⟨l, r⟩ := low (by linarith only [narrow])
  rcases h.ac.far wide.le (by linarith only [narrow]) with t | t
  · exact t.noSmallOwner (by linarith only [narrow]) l r h.right.positive
      dev rb (h.tanLeft (rb.trans r.le))
  · exact t.noSmallOwner (by linarith only [narrow]) r l h.left.positive
      (by linarith only [dev] : α + β - 120 ≤ 78 * (c.x - B + (a.x - A)))
      la (h.tanRight (la.trans l.le))

/-- The two paths, the forbidden fork and the middle peak exhaust the
three-exterior configurations allowed by the sector bounds. -/
theorem noThreeAroundInterior (hu : 3466 / 100000 < u)
    (h : Sector u a b c α β e₁ e₂ A B C) : False := by
  have span : α + β < 158 := by linarith only [h.span, h.left.coarse, h.right.coarse]
  have sa : α < 120 := by linarith only [span, h.bc.gap]
  have sb : β < 120 := by linarith only [span, h.ab.gap]
  rcases h.ab.close sa with ab | ba <;> rcases h.bc.close sb with bc | cb
  · obtain ⟨start, length⟩ := path hu ab bc
    linarith only [h.span, length, h.left.initial ab.side start, h.right.coarse]
  · exact h.noPeak ab cb
  · exact noFork bc ba
  · obtain ⟨start, length⟩ := path hu cb ba
    linarith only [h.span, length, h.right.initial cb.side start, h.left.coarse]

/-- The local inequalities admit a genuine two-arrow path and a principal
test on its outer pair. These numbers witness consistency of the abstract
conditions only and make no claim about a realization by plane triangles. -/
theorem localExample :
    ∃ a b c : Normal, Pair (3467 / 100000) a b 65 ∧
      Pair (3467 / 100000) b c 90 ∧ Pair (3467 / 100000) a c 155 ∧
      Arrow (3467 / 100000) true a b 65 ∧ Arrow (3467 / 100000) true b c 90 := by
  let a : Normal := ⟨1 / 100, 9 / 100, true, by norm_num, by norm_num⟩
  let b : Normal := ⟨5 / 100, 16 / 100, true, by norm_num, by norm_num⟩
  let c : Normal := ⟨1 / 10, 38 / 100, true, by norm_num, by norm_num⟩
  have ab : Arrow (3467 / 100000) true a b 65 := by
    constructor <;> norm_num [Long, a, b]
  have bc : Arrow (3467 / 100000) true b c 90 := by
    constructor <;> norm_num [Long, b, c]
  have ca : Test (3467 / 100000) false c a 155 := by
    constructor <;> norm_num [Long, a, c]
  exact ⟨a, b, c, ⟨by norm_num, fun _ => Or.inl ab, by norm_num⟩,
    ⟨by norm_num, fun _ => Or.inl bc, by norm_num⟩,
    ⟨by norm_num, by norm_num, fun _ _ => Or.inr ca⟩, ab, bc⟩

end TrianglePacking.Cycle


