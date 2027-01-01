import TrianglePacking.Geometry
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# From vertex certificates to solid triangles

We use barycentric coordinates for closed triangles and their interiors.
Every triangle passed to the strict separation result is nondegenerate:
a unit equilateral triangle has squared edge determinant 3/4.
-/

noncomputable section
namespace TrianglePacking

/-- The point with the given barycentric weights, when they sum to one. -/
def bary (T : Tri) (a b c : ℝ) : Point :=
  (a * T.a.1 + b * T.b.1 + c * T.c.1, a * T.a.2 + b * T.b.2 + c * T.c.2)

/-- The closed, filled triangle, including all three edges. -/
def ClosedTri (T : Tri) (x : Point) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = bary T a b c

/-- The interior of a nondegenerate triangle, in barycentric coordinates. -/
def OpenTri (T : Tri) (x : Point) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ x = bary T a b c

theorem OpenTri.closed {T : Tri} {x : Point} (hx : OpenTri T x) : ClosedTri T x := by
  obtain ⟨a, b, c, ha, hb, hc, hs, he⟩ := hx
  exact ⟨a, b, c, ha.le, hb.le, hc.le, hs, he⟩

theorem dot_bary (n : Point) (T : Tri) (a b c : ℝ) :
    dot n (bary T a b c) = a * dot n T.a + b * dot n T.b + c * dot n T.c := by
  simp only [dot, bary]
  ring

/-- A closed half-plane containing all vertices contains the entire triangle. -/
theorem ClosedTri.upper {T : Tri} {x n : Point} {k : ℝ} (hx : ClosedTri T x)
    (hv : AllV T (fun v => dot n v ≤ k)) : dot n x ≤ k := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx
  rw [dot_bary]
  calc
    _ ≤ a * k + b * k + c * k :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv.1 ha)
        (mul_le_mul_of_nonneg_left hv.2.1 hb)) (mul_le_mul_of_nonneg_left hv.2.2 hc)
    _ = k := by rw [← add_mul, ← add_mul, hs, one_mul]

theorem ClosedTri.lower {T : Tri} {x n : Point} {k : ℝ} (hx : ClosedTri T x)
    (hv : AllV T (fun v => k ≤ dot n v)) : k ≤ dot n x := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx
  rw [dot_bary]
  calc
    k = a * k + b * k + c * k := by rw [← add_mul, ← add_mul, hs, one_mul]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv.1 ha)
        (mul_le_mul_of_nonneg_left hv.2.1 hb)) (mul_le_mul_of_nonneg_left hv.2.2 hc)

/-- The three vertex inequalities imply containment of every point in the hull.
Apply the half-plane lemma with normal x, using 0 ≤ |x - v|² for each vertex v. -/
theorem Inside.closed {T : Tri} {r : ℝ} (hin : Inside T r) {x : Point}
    (hx : ClosedTri T x) : dot x x ≤ r ^ 2 := by
  have bound (v : Point) (hv : dot v v ≤ r ^ 2) :
      dot x v ≤ (dot x x + r ^ 2) / 2 := by
    unfold dot at hv ⊢
    linarith only [hv, sq_nonneg (x.1 - v.1), sq_nonneg (x.2 - v.2)]
  have hu := hx.upper (n := x) (k := (dot x x + r ^ 2) / 2)
    ⟨bound T.a hin.1, bound T.b hin.2.1, bound T.c hin.2.2⟩
  linarith only [hu]

/-- Two unit vectors at angle 60 degrees span the plane. -/
private theorem normal_zero {u v n : Point} (hu : dot u u = 1) (hv : dot v v = 1)
    (huv : dot u v = 1 / 2) (hnu : dot n u = 0) (hnv : dot n v = 0) :
    n = (0, 0) := by
  have hdet : u.1 * v.2 - u.2 * v.1 ≠ 0 := by
    have hid : (u.1 * v.2 - u.2 * v.1) ^ 2 = dot u u * dot v v - (dot u v) ^ 2 := by
      unfold dot
      ring
    intro hz
    rw [hu, hv, huv, hz] at hid
    norm_num at hid
  unfold dot at hnu hnv
  apply Prod.ext
  · change n.1 = 0
    apply mul_right_cancel₀ hdet
    linear_combination v.2 * hnu - u.2 * hnv
  · change n.2 = 0
    apply mul_right_cancel₀ hdet
    linear_combination u.1 * hnv - v.1 * hnu

/-- No line contains all the vertices of a unit equilateral triangle. -/
theorem UnitTri.not_constant {T : Tri} (ht : UnitTri T) {n : Point}
    (hn : n ≠ (0, 0)) (k : ℝ) : ¬ AllV T (fun v => dot n v = k) := by
  rintro ⟨ha, hb, hc⟩
  obtain ⟨hab, hbc, hca⟩ := ht
  unfold d2 at hab hbc hca
  unfold dot at ha hb hc
  apply hn
  apply normal_zero (u := (T.a.1 - T.b.1, T.a.2 - T.b.2))
    (v := (T.a.1 - T.c.1, T.a.2 - T.c.2))
  · simp only [dot]
    linear_combination hab
  · simp only [dot]
    linear_combination hca
  · simp only [dot]
    linear_combination (hab + hca - hbc) / 2
  · simp only [dot]
    linear_combination ha - hb
  · simp only [dot]
    linear_combination ha - hc

/-- A positive weighted average reaches an upper bound only when all three
terms do. For a nonzero normal, nondegeneracy rules this out. -/
theorem OpenTri.strict {T : Tri} {x n : Point} {k : ℝ} (hx : OpenTri T x)
    (ht : UnitTri T) (hn : n ≠ (0, 0)) (hv : AllV T (fun v => dot n v ≤ k)) :
    dot n x < k := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx
  rw [dot_bary]
  apply lt_of_not_ge
  intro h
  have h₁ := mul_le_mul_of_nonneg_left hv.1 ha.le
  have h₂ := mul_le_mul_of_nonneg_left hv.2.1 hb.le
  have h₃ := mul_le_mul_of_nonneg_left hv.2.2 hc.le
  have hk : a * k + b * k + c * k = k := by rw [← add_mul, ← add_mul, hs, one_mul]
  apply ht.not_constant hn k
  refine ⟨mul_left_cancel₀ ha.ne' ?_, mul_left_cancel₀ hb.ne' ?_, mul_left_cancel₀ hc.ne' ?_⟩
  all_goals linarith only [h₁, h₂, h₃, h, hk]

/-- The interior of the first triangle misses even the closed second triangle. -/
theorem Sep.excludes {T U : Tri} (hsep : Sep T U) (ht : UnitTri T) :
    ∀ x : Point, OpenTri T x → ¬ ClosedTri U x := by
  obtain ⟨n, hn, k, hT, hU⟩ := hsep
  intro x hx hy
  exact (hx.strict ht hn hT).not_ge (hy.lower hU)

/-- Weak separation is enough to certify disjoint interiors. -/
theorem Sep.disjoint {T U : Tri} (hsep : Sep T U) (ht : UnitTri T) :
    ∀ x : Point, OpenTri T x → ¬ OpenTri U x := by
  intro x hx hy
  exact hsep.excludes ht x hx hy.closed

/-- Any contact between the closed triangles lies on the separating line.
There is no restriction on the number of contact points along that line. -/
theorem Sep.contact_line {T U : Tri} (hsep : Sep T U) :
    ∃ n : Point, n ≠ (0, 0) ∧ ∃ k : ℝ,
      ∀ x : Point, ClosedTri T x → ClosedTri U x → dot n x = k := by
  obtain ⟨n, hn, k, hT, hU⟩ := hsep
  exact ⟨n, hn, k, fun _ hx hy => le_antisymm (hx.upper hT) (hy.lower hU)⟩

/-- A packing in the closed disk of positive radius r centered at the origin.
The inequalities quantify over all points of each filled triangle. -/
def Packing {n : ℕ} (T : Fin n → Tri) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i, UnitTri (T i)) ∧
  (∀ i x, ClosedTri (T i) x → dot x x ≤ r ^ 2) ∧
  ∀ i j, i ≠ j → ∀ x, OpenTri (T i) x → ¬ OpenTri (T j) x

/-- To build a packing it suffices to check finitely many vertex inequalities,
with just one separating line for each unordered pair. -/
theorem packing_of_certificates {n : ℕ} {T : Fin n → Tri} {r : ℝ} (hr : 0 < r)
    (htri : ∀ i, UnitTri (T i) ∧ Inside (T i) r)
    (hsep : ∀ i j, i < j → Sep (T i) (T j)) : Packing T r := by
  refine ⟨hr, fun i => (htri i).1, fun i _ hx => (htri i).2.closed hx, ?_⟩
  intro i j hne x hx hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hsep i j h).disjoint (htri i).1 x hx hy
  · exact (hsep j i h).disjoint (htri j).1 x hy hx

end TrianglePacking
