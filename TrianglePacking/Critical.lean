import TrianglePacking.FourPairs

/-! # Local data at the four-triangle minimum

The two weak inequalities in the short-gap rule require retaining
their equality cases. In particular we now include 120° in this rule.
For longer gaps strictly above 120° we reuse the earlier test. -/
noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open TrianglePacking.Cycle

abbrev OnDisk (v : Normal) := Bound R₄ v

def FullArc (v w : Normal) (g : ℝ) : Prop :=
  0 ≤ g ∧ (g ≤ 180 → Alternative true v w g ∨ Alternative false w v g)

structure Arrow (turn : Bool) (v w : Normal) (g : ℝ) : Prop where
  side : Long v turn
  tail : v.x < 56 / 1000
  rise : u + 112 / 100 * v.x ≤ w.x
  low : g ≤ 85 → v.x ≤ u
  near : g ≤ 58 → Long w turn →
    68 / 1000 < w.x ∨ u + (835 / 1000) * (34 / 1000) < w.x
  bottom : w.x = u → v.x = 0 ∧ v.p = q ∧ (g = 60 ∨ g = 120)
  peak : g ≤ 85 → u ≤ v.x →
    v.x = u ∧ v.p = pStar ∧ w.x = t ∧ w.p = 1/2 ∧ g = 60

structure Pair (v w : Normal) (g : ℝ) : Prop where
  gap : 48 < g
  close : g ≤ 120 → Arrow true v w g ∨ Arrow false w v g
  far : 120 < g → g ≤ 170 → Test u true v w g ∨ Test u false w v g
  opposite : 120 < g → g ≤ 180 → Long v false → Long w true →
    0.008*(180-g) ≤ v.x+w.x

end TrianglePacking.FourLocal.Rigid
