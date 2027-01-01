import TrianglePacking.Solid

/-!
# From a separating line to a separating side

Keep a maximizing vertex of the first triangle and a minimizing vertex of
the second. A perturbation perpendicular to the sum of the first vertex's
two outgoing edges preserves the sum of its two support slacks. Choose
the sign so the gap between the two vertices does not decrease. The
largest of four normalized slack losses then gives a separating normal
with at least one new equality. The positive slack sum keeps it nonzero.
-/

noncomputable section
namespace TrianglePacking

/-- A weak separating line containing a full edge of the first triangle. -/
def EdgeSep (T U : Tri) : Prop :=
  ∃ (n : Point) (k : ℝ), n ≠ (0, 0) ∧
    AllV T (fun v => dot n v ≤ k) ∧ AllV U (fun v => k ≤ dot n v) ∧
    ((dot n T.a = k ∧ dot n T.b = k) ∨ (dot n T.b = k ∧ dot n T.c = k) ∨
      (dot n T.c = k ∧ dot n T.a = k))

namespace Axis

variable {T U : Tri} {x y z a b c n : Point}

private def flip (n : Point) : Point := (-n.1, -n.2)

private theorem dot_flip (n v : Point) : dot (flip n) v = -dot n v := by
  simp only [flip, dot]
  ring

private def OrderV (T : Tri) (x y z : Point) : Prop :=
  (x = T.a ∧ y = T.b ∧ z = T.c) ∨ (x = T.b ∧ y = T.c ∧ z = T.a) ∨
    (x = T.c ∧ y = T.a ∧ z = T.b)

private theorem OrderV.all (h : OrderV T x y z) (P : Point → Prop) :
    AllV T P ↔ P x ∧ P y ∧ P z := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [AllV] <;> tauto

private theorem maximum (T : Tri) (n : Point) :
    ∃ x y z, OrderV T x y z ∧ dot n y ≤ dot n x ∧ dot n z ≤ dot n x := by
  rcases le_total (dot n T.b) (dot n T.a) with ba | ab
  · rcases le_total (dot n T.c) (dot n T.a) with ca | ac
    · exact ⟨T.a, T.b, T.c, Or.inl ⟨rfl, rfl, rfl⟩, ba, ca⟩
    · exact ⟨T.c, T.a, T.b, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), ac, ba.trans ac⟩
  · rcases le_total (dot n T.c) (dot n T.b) with cb | bc
    · exact ⟨T.b, T.c, T.a, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), cb, ab⟩
    · exact ⟨T.c, T.a, T.b, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), ab.trans bc, bc⟩

private theorem minimum (T : Tri) (n : Point) :
    ∃ x y z, OrderV T x y z ∧ dot n x ≤ dot n y ∧ dot n x ≤ dot n z := by
  obtain ⟨x, y, z, h, hy, hz⟩ := maximum T (flip n)
  simp only [dot_flip, neg_le_neg_iff] at hy hz
  exact ⟨x, y, z, h, hy, hz⟩

private theorem finishLeft (ht : OrderV T x y z) (hu : OrderV U a b c)
    (hn : n ≠ (0, 0)) (xy : dot n y ≤ dot n x) (xz : dot n z ≤ dot n x)
    (ab : dot n a ≤ dot n b) (ac : dot n a ≤ dot n c) (gap : dot n x ≤ dot n a)
    (eq : dot n x = dot n y ∨ dot n x = dot n z) : EdgeSep T U := by
  refine ⟨n, dot n x, hn, (ht.all _).mpr ⟨le_rfl, xy, xz⟩,
    (hu.all _).mpr ⟨gap, gap.trans ab, gap.trans ac⟩, ?_⟩
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases eq with eq | eq <;> simp [eq]

private theorem finish (ht : OrderV T x y z) (hu : OrderV U a b c)
    (hn : n ≠ (0, 0)) (xy : dot n y ≤ dot n x) (xz : dot n z ≤ dot n x)
    (ab : dot n a ≤ dot n b) (ac : dot n a ≤ dot n c) (gap : dot n x ≤ dot n a)
    (eq : dot n x = dot n y ∨ dot n x = dot n z ∨ dot n a = dot n b ∨ dot n a = dot n c) :
    EdgeSep T U ∨ EdgeSep U T := by
  rcases eq with e | e | e
  · exact Or.inl (finishLeft ht hu hn xy xz ab ac gap (.inl e))
  · exact Or.inl (finishLeft ht hu hn xy xz ab ac gap (.inr e))
  right
  have ne : flip n ≠ (0, 0) := by
    intro h
    apply hn
    simpa [flip, Prod.ext_iff] using h
  apply finishLeft hu ht ne
  all_goals simp only [dot_flip, neg_le_neg_iff, neg_inj]
  all_goals assumption

/-- Scale the original normal by t and add the perturbation scaled by u.
If any original constraint is already tight, leave the normal unchanged. -/
private theorem scale {A B C D P Q R S : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (sum : P + Q = 0) (nz : P ≠ 0) :
    ∃ t u : ℝ, 0 < t ∧ 0 ≤ u ∧
      0 ≤ t*A+u*P ∧ 0 ≤ t*B+u*Q ∧ 0 ≤ t*C+u*R ∧ 0 ≤ t*D+u*S ∧
      (t*A+u*P = 0 ∨ t*B+u*Q = 0 ∨ t*C+u*R = 0 ∨ t*D+u*S = 0) := by
  by_cases h : A = 0 ∨ B = 0 ∨ C = 0 ∨ D = 0
  · exact ⟨1, 0, by norm_num, le_rfl, by simpa using ha, by simpa using hb,
      by simpa using hc, by simpa using hd, by simpa using h⟩
  push Not at h
  have a := lt_of_le_of_ne ha h.1.symm
  have b := lt_of_le_of_ne hb h.2.1.symm
  have c := lt_of_le_of_ne hc h.2.2.1.symm
  have d := lt_of_le_of_ne hd h.2.2.2.symm
  let t := max (max (-P / A) (-Q / B)) (max (-R / C) (-S / D))
  have pa : -P ≤ t * A := (div_le_iff₀ a).mp ((le_max_left _ _).trans (le_max_left _ _))
  have pb : -Q ≤ t * B := (div_le_iff₀ b).mp ((le_max_right _ _).trans (le_max_left _ _))
  have pc : -R ≤ t * C := (div_le_iff₀ c).mp ((le_max_left _ _).trans (le_max_right _ _))
  have pd : -S ≤ t * D := (div_le_iff₀ d).mp ((le_max_right _ _).trans (le_max_right _ _))
  have tp : 0 < t := by
    by_contra! bad
    apply nz
    linarith only [sum, pa, pb, mul_nonpos_of_nonpos_of_nonneg bad ha,
      mul_nonpos_of_nonpos_of_nonneg bad hb]
  refine ⟨t, 1, tp, zero_le_one, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have ch : t = max (-P / A) (-Q / B) ∨ t = max (-R / C) (-S / D) := max_choice _ _
  rcases ch with e | e
  · rcases max_choice (-P / A) (-Q / B) with f | f
    · exact Or.inl (by linarith only [(eq_div_iff a.ne').mp (e.trans f)])
    · exact Or.inr (Or.inl (by linarith only [(eq_div_iff b.ne').mp (e.trans f)]))
  · rcases max_choice (-R / C) (-S / D) with f | f
    · exact Or.inr (Or.inr (Or.inl (by linarith only [(eq_div_iff c.ne').mp (e.trans f)])))
    · exact Or.inr (Or.inr (Or.inr (by linarith only [(eq_div_iff d.ne').mp (e.trans f)])))


private theorem perturb (a : Point)
    (total : 0 < (dot n x - dot n y) + (dot n x - dot n z)) :
    ∃ q : Point, q ≠ (0, 0) ∧ dot q x ≤ dot q a ∧
      (dot q x - dot q y) + (dot q x - dot q z) = 0 := by
  let p : Point := (2*x.2-y.2-z.2, -(2*x.1-y.1-z.1))
  have nz : p ≠ (0, 0) := by
    intro eq
    apply total.ne'
    have h₁ : 2*x.2-y.2-z.2 = 0 := congrArg Prod.fst eq
    have h₂ : -(2*x.1-y.1-z.1) = 0 := congrArg Prod.snd eq
    unfold dot
    linear_combination n.2 * h₁ - n.1 * h₂
  have sum : (dot p x - dot p y) + (dot p x - dot p z) = 0 := by
    simp only [dot, p]
    ring
  rcases le_total (dot p x) (dot p a) with fwd | rev
  · exact ⟨p, nz, fwd, sum⟩
  · refine ⟨flip p, ?_, ?_, ?_⟩
    · intro eq
      apply nz
      simpa [flip, Prod.ext_iff] using eq
    · simpa only [dot_flip, neg_le_neg_iff] using rev
    · simp only [dot_flip]
      linarith only [sum]

private theorem rotate (hT : UnitTri T) (ht : OrderV T x y z) (hu : OrderV U a b c)
    (hn : n ≠ (0, 0)) (xy : dot n y ≤ dot n x) (xz : dot n z ≤ dot n x)
    (ab : dot n a ≤ dot n b) (ac : dot n a ≤ dot n c) (gap : dot n x ≤ dot n a) :
    EdgeSep T U ∨ EdgeSep U T := by
  have total : 0 < (dot n x - dot n y) + (dot n x - dot n z) := by
    by_contra! bad
    apply hT.not_constant hn (dot n x)
    exact (ht.all _).mpr ⟨rfl, by linarith, by linarith⟩
  obtain ⟨q, qne, qgap, sum⟩ := perturb a total
  have nz : dot q x - dot q y ≠ 0 := by
    intro zero
    apply hT.not_constant qne (dot q x)
    exact (ht.all _).mpr ⟨rfl, by linarith only [zero], by linarith only [sum, zero]⟩
  obtain ⟨t, u, tp, up, h₁, h₂, h₃, h₄, eq⟩ :=
    scale (R := dot q b - dot q a) (S := dot q c - dot q a)
      (sub_nonneg.mpr xy) (sub_nonneg.mpr xz) (sub_nonneg.mpr ab) (sub_nonneg.mpr ac) sum nz
  let m : Point := (t*n.1 + u*q.1, t*n.2 + u*q.2)
  have dm (v : Point) : dot m v = t * dot n v + u * dot q v := by
    simp only [dot, m]
    ring
  have mne : m ≠ (0, 0) := by
    have pos : 0 < (dot m x - dot m y) + (dot m x - dot m z) := by
      simp only [dm]
      linarith only [mul_pos tp total, congrArg (u * ·) sum]
    intro hz
    rw [hz] at pos
    norm_num [dot] at pos
  apply finish ht hu mne
  all_goals simp only [dm]
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]
  · exact add_le_add (mul_le_mul_of_nonneg_left gap tp.le) (mul_le_mul_of_nonneg_left qgap up)
  · rcases eq with e | e | e | e
    · exact Or.inl (by linarith only [e])
    · exact Or.inr (Or.inl (by linarith only [e]))
    · exact Or.inr (Or.inr (Or.inl (by linarith only [e])))
    · exact Or.inr (Or.inr (Or.inr (by linarith only [e])))

end Axis

/-- A separating side supplies a separating line. -/
theorem EdgeSep.sep {T U : Tri} (h : EdgeSep T U) : Sep T U := by
  obtain ⟨n, k, hn, ht, hu, _⟩ := h
  exact ⟨n, hn, k, ht, hu⟩

/-- Finite separating-axis reduction. The first triangle is nondegenerate.
No side length assumption on the second triangle is needed. -/
theorem Sep.edgeSep {T U : Tri} (h : Sep T U) (hT : UnitTri T) :
    EdgeSep T U ∨ EdgeSep U T := by
  obtain ⟨n, hn, k, ht, hu⟩ := h
  obtain ⟨x, y, z, tx, xy, xz⟩ := Axis.maximum T n
  obtain ⟨a, b, c, ua, ab, ac⟩ := Axis.minimum U n
  have gap := ((tx.all _).mp ht).1.trans ((ua.all _).mp hu).1
  exact Axis.rotate hT tx ua hn xy xz ab ac gap

end TrianglePacking

