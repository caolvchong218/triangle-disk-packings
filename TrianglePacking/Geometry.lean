import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Elementary coordinates. Separation is weak, so common edges are allowed. -/
noncomputable section
namespace TrianglePacking

abbrev Point := ℝ × ℝ

structure Tri where
  a : Point
  b : Point
  c : Point

def dot (u v : Point) : ℝ := u.1*v.1 + u.2*v.2
def d2 (u v : Point) : ℝ := (u.1-v.1)^2 + (u.2-v.2)^2

def UnitTri (T : Tri) : Prop :=
  d2 T.a T.b = 1 ∧ d2 T.b T.c = 1 ∧ d2 T.c T.a = 1

def AllV (T : Tri) (p : Point → Prop) : Prop := p T.a ∧ p T.b ∧ p T.c

def Inside (T : Tri) (r : ℝ) : Prop := AllV T (fun v => dot v v ≤ r^2)

def Sep (T U : Tri) : Prop :=
  ∃ n : Point, n ≠ (0,0) ∧ ∃ k : ℝ, AllV T (fun v => dot n v ≤ k) ∧
    AllV U (fun v => k ≤ dot n v)

end TrianglePacking
