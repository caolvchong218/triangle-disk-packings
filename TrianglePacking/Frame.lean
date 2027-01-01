import TrianglePacking.ThreeDirection

/-!
# Side coordinates of a unit equilateral triangle

The first two vertices specify the side. Its outward normal and the
counterclockwise tangent form the local basis. No handedness is assumed
for the input vertices. All directions in this file are in radians.
-/

noncomputable section
namespace TrianglePacking
open Real ThreeLower

def frameTangent (n : Point) : Point := (-n.2, n.1)

structure SideFrame (T : Tri) (φ A z : ℝ) : Prop where
  a : dot (normal φ) T.a = A
  b : dot (normal φ) T.b = A
  c : dot (normal φ) T.c = A - H
  tc : dot (frameTangent (normal φ)) T.c = z
  ends :
    (dot (frameTangent (normal φ)) T.a = z + 1/2 ∧
     dot (frameTangent (normal φ)) T.b = z - 1/2) ∨
    (dot (frameTangent (normal φ)) T.a = z - 1/2 ∧
     dot (frameTangent (normal φ)) T.b = z + 1/2)

theorem frame_dot (φ : ℝ) (m p : Point) :
    dot m p = dot (normal φ) m * dot (normal φ) p +
      dot (frameTangent (normal φ)) m * dot (frameTangent (normal φ)) p := by
  have hu := normal_unit φ
  simp only [dot, frameTangent] at hu ⊢
  linear_combination -(m.1*p.1+m.2*p.2)*hu

theorem frame_norm (φ : ℝ) (p : Point) :
    dot p p = dot (normal φ) p ^ 2 + dot (frameTangent (normal φ)) p ^ 2 := by
  simpa only [sq] using frame_dot φ p p

theorem frame_projection (φ θ : ℝ) (p : Point) :
    dot (normal θ) p = dot (normal φ) p * cos (θ-φ) +
      dot (frameTangent (normal φ)) p * sin (θ-φ) := by
  rw [frame_dot φ (normal θ) p, cos_sub, sin_sub]
  simp only [dot, frameTangent, normal]
  ring

theorem exists_frame_angle (n : Point) (hn : dot n n = 1) : ∃ φ : ℝ, normal φ = n := by
  unfold dot at hn
  have lo : -1 ≤ n.1 := by nlinarith [sq_nonneg n.2]
  have hi : n.1 ≤ 1 := by nlinarith [sq_nonneg n.2]
  have hs : sin (arccos n.1) = |n.2| := by
    rw [Real.sin_arccos, show 1 - n.1^2 = n.2^2 by linarith only [hn], sqrt_sq_eq_abs]
  rcases le_total 0 n.2 with h | h
  · exact ⟨arccos n.1, Prod.ext (Real.cos_arccos lo hi) (hs.trans (abs_of_nonneg h))⟩
  · refine ⟨-arccos n.1, Prod.ext ?_ ?_⟩
    · change cos (-arccos n.1) = n.1
      rw [cos_neg, Real.cos_arccos lo hi]
    · change sin (-arccos n.1) = n.2
      rw [sin_neg, hs, abs_of_nonpos h, neg_neg]

variable {T : Tri} {φ A z : ℝ}

/-- The vector from the apex to the midpoint of the side has length H.
Its normalization fixes the sign of the outward normal. -/
theorem UnitTri.sideFrame (ht : UnitTri T) : ∃ φ A z : ℝ, SideFrame T φ A z := by
  obtain ⟨ab,bc,ca⟩ := ht
  unfold d2 at ab bc ca
  obtain ⟨n,hx,hy⟩ : ∃ n : Point,
      H*n.1 = (T.a.1+T.b.1)/2-T.c.1 ∧ H*n.2 = (T.a.2+T.b.2)/2-T.c.2 := by
    refine ⟨(((T.a.1+T.b.1)/2-T.c.1)/H, ((T.a.2+T.b.2)/2-T.c.2)/H), ?_, ?_⟩ <;>
      dsimp <;> rw [mul_comm H, div_mul_cancel₀ _ H_pos.ne']
  have hn : dot n n = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 H_pos.ne')
    calc
      H^2 * dot n n = (H*n.1)^2 + (H*n.2)^2 := by unfold dot; ring
      _ = H^2 * 1 := by
        rw [hx, hy]
        linear_combination (ca+bc)/2 - ab/4 - H_sq
  obtain ⟨φ, rfl⟩ := exists_frame_angle n hn
  have hb : dot (normal φ) T.b = dot (normal φ) T.a := by
    apply mul_left_cancel₀ H_pos.ne'
    unfold dot
    linear_combination (T.b.1-T.a.1)*hx + (T.b.2-T.a.2)*hy + (bc-ca)/2
  have hc : dot (normal φ) T.c = dot (normal φ) T.a - H := by
    apply mul_left_cancel₀ H_pos.ne'
    unfold dot
    linear_combination (T.c.1-T.a.1)*hx + (T.c.2-T.a.2)*hy + (ab-3*ca-bc)/4 + H_sq
  let m := frameTangent (normal φ)
  have mean : dot m T.a + dot m T.b = 2 * dot m T.c := by
    simp only [m, frameTangent, dot]
    linear_combination 2*(normal φ).2*hx - 2*(normal φ).1*hy
  have len : (dot m T.a - dot m T.b)^2 = (1:ℝ)^2 := by
    have id : (dot (normal φ) T.a - dot (normal φ) T.b)^2 +
        (dot m T.a - dot m T.b)^2 = 1 := by
      simp only [m, frameTangent, dot] at hn ⊢
      linear_combination ab + ((T.a.1-T.b.1)^2+(T.a.2-T.b.2)^2)*hn
    rw [hb, sub_self] at id
    linarith only [id]
  refine ⟨φ, dot (normal φ) T.a, dot m T.c, rfl, hb, hc, rfl, ?_⟩
  change (dot m T.a = dot m T.c + 1/2 ∧ dot m T.b = dot m T.c - 1/2) ∨
    (dot m T.a = dot m T.c - 1/2 ∧ dot m T.b = dot m T.c + 1/2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp len with h | h
  · left; constructor <;> linarith only [mean,h]
  · right; constructor <;> linarith only [mean,h]

/-- Equivalent vertex tests in local coordinates, independent of the
order in which the two endpoints were presented. -/
theorem SideFrame.coords_iff (f : SideFrame T φ A z) (P : ℝ → ℝ → Prop) :
    AllV T (fun p => P (dot (normal φ) p) (dot (frameTangent (normal φ)) p)) ↔
      P A (z+1/2) ∧ P A (z-1/2) ∧ P (A-H) z := by
  rcases f.ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp only [AllV, f.a, f.b, f.c, f.tc, ha, hb]
  exact and_left_comm

theorem SideFrame.inside_iff (f : SideFrame T φ A z) (r : ℝ) :
    Inside T r ↔ A^2+(z+1/2)^2 ≤ r^2 ∧ A^2+(z-1/2)^2 ≤ r^2 ∧ (A-H)^2+z^2 ≤ r^2 := by
  unfold Inside
  simp_rw [frame_norm φ]
  exact f.coords_iff (fun x y => x^2+y^2 ≤ r^2)

theorem SideFrame.projections (f : SideFrame T φ A z) (θ : ℝ) (P : ℝ → Prop) :
    AllV T (fun p => P (dot (normal θ) p)) ↔
      P (A*cos (θ-φ)+(z+1/2)*sin (θ-φ)) ∧
      P (A*cos (θ-φ)+(z-1/2)*sin (θ-φ)) ∧
      P ((A-H)*cos (θ-φ)+z*sin (θ-φ)) := by
  simp_rw [frame_projection φ θ]
  exact f.coords_iff (fun x y => P (x*cos (θ-φ)+y*sin (θ-φ)))

theorem SideFrame.test_iff (f : SideFrame T φ A z) (θ k : ℝ) :
    AllV T (fun p => dot (normal θ) p ≤ k) ↔
      A*cos (θ-φ)+(z+1/2)*sin (θ-φ) ≤ k ∧
      A*cos (θ-φ)+(z-1/2)*sin (θ-φ) ≤ k ∧
      (A-H)*cos (θ-φ)+z*sin (θ-φ) ≤ k :=
  f.projections θ (· ≤ k)

/-- Every nonzero outward test constant along the chosen side is a
positive multiple of its normal. Weak inequalities suffice at the apex. -/
theorem SideFrame.orient (f : SideFrame T φ A z) {m : Point} (hm : m ≠ (0,0))
    (hab : dot m T.a = dot m T.b) (hc : dot m T.c ≤ dot m T.a) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Point, dot m p = r * dot (normal φ) p := by
  rw [frame_dot φ m T.a, frame_dot φ m T.b, f.a, f.b] at hab
  have ht : dot (frameTangent (normal φ)) m = 0 := by
    rcases f.ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rw [ha,hb] at hab <;> linarith only [hab]
  have proj (p : Point) : dot m p = dot (normal φ) m * dot (normal φ) p := by
    rw [frame_dot φ m p, ht, zero_mul, add_zero]
  refine ⟨dot (normal φ) m, ?_, proj⟩
  rw [proj T.c, proj T.a, f.c, f.a] at hc
  by_contra! bad
  rcases lt_or_eq_of_le bad with neg | zero
  · linarith only [hc, mul_neg_of_neg_of_pos neg H_pos]
  · apply hm
    have hx := proj (1,0)
    have hy := proj (0,1)
    rw [zero] at hx hy
    exact Prod.ext (by simpa [dot] using hx) (by simpa [dot] using hy)

private theorem cos120 : cos (2*π/3) = -(1/2) := by
  rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]

private theorem sin120 : sin (2*π/3) = H := by
  rw [show 2*π/3 = π-π/3 by ring, sin_pi_sub, sin60]

private theorem projPlus (φ : ℝ) (p : Point) :
    dot (normal (φ+2*π/3)) p =
      -dot (normal φ) p / 2 + H*dot (frameTangent (normal φ)) p := by
  rw [frame_projection φ, add_sub_cancel_left, cos120, sin120]
  ring

private theorem projMinus (φ : ℝ) (p : Point) :
    dot (normal (φ-2*π/3)) p =
      -dot (normal φ) p / 2 - H*dot (frameTangent (normal φ)) p := by
  rw [frame_projection φ, show φ-2*π/3-φ = -(2*π/3) by ring, cos_neg, sin_neg, cos120, sin120]
  ring

private theorem tanPlus (φ : ℝ) (p : Point) :
    dot (frameTangent (normal (φ+2*π/3))) p =
      -H*dot (normal φ) p - dot (frameTangent (normal φ)) p / 2 := by
  simp only [dot, frameTangent, normal, Real.cos_add, Real.sin_add, cos120, sin120]
  ring

private theorem tanMinus (φ : ℝ) (p : Point) :
    dot (frameTangent (normal (φ-2*π/3))) p =
      H*dot (normal φ) p - dot (frameTangent (normal φ)) p / 2 := by
  simp only [dot, frameTangent, normal, Real.cos_sub, Real.sin_sub, cos120, sin120]
  ring

/-- Both cyclic permutations are framed simultaneously. The ordering of
the two new normals depends precisely on the original vertex order. -/
theorem SideFrame.rotations (f : SideFrame T φ A z) :
    (SideFrame ⟨T.b,T.c,T.a⟩ (φ+2*π/3) (-A/2+H*(1/2+z)) (-H*(A-H/3)-z/2) ∧
     SideFrame ⟨T.c,T.a,T.b⟩ (φ-2*π/3) (-A/2+H*(1/2-z)) (H*(A-H/3)-z/2)) ∨
    (SideFrame ⟨T.c,T.a,T.b⟩ (φ+2*π/3) (-A/2+H*(1/2+z)) (-H*(A-H/3)-z/2) ∧
     SideFrame ⟨T.b,T.c,T.a⟩ (φ-2*π/3) (-A/2+H*(1/2-z)) (H*(A-H/3)-z/2)) := by
  rcases f.ends with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · right
    constructor <;> refine ⟨?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩
    all_goals simp only [projPlus, projMinus, tanPlus, tanMinus, f.a, f.b, f.c, f.tc, ha, hb]
    all_goals linarith only [H_sq]
  · left
    constructor <;> refine ⟨?_,?_,?_,?_,Or.inr ⟨?_,?_⟩⟩
    all_goals simp only [projPlus, projMinus, tanPlus, tanMinus, f.a, f.b, f.c, f.tc, ha, hb]
    all_goals linarith only [H_sq]

theorem SideFrame.rotatePlus (f : SideFrame T φ A z) :
    SideFrame ⟨T.b,T.c,T.a⟩ (φ+2*π/3) (-A/2+H*(1/2+z)) (-H*(A-H/3)-z/2) ∨
    SideFrame ⟨T.c,T.a,T.b⟩ (φ+2*π/3) (-A/2+H*(1/2+z)) (-H*(A-H/3)-z/2) :=
  f.rotations.imp And.left And.left

theorem SideFrame.rotateMinus (f : SideFrame T φ A z) :
    SideFrame ⟨T.b,T.c,T.a⟩ (φ-2*π/3) (-A/2+H*(1/2-z)) (H*(A-H/3)-z/2) ∨
    SideFrame ⟨T.c,T.a,T.b⟩ (φ-2*π/3) (-A/2+H*(1/2-z)) (H*(A-H/3)-z/2) :=
  f.rotations.symm.imp And.right And.right

private theorem rotated_support {θ S w : ℝ}
    (h : SideFrame ⟨T.b,T.c,T.a⟩ θ S w ∨ SideFrame ⟨T.c,T.a,T.b⟩ θ S w) :
    AllV T (fun p => dot (normal θ) p ≤ S) ∧ dot (normal θ) T.c = S ∧
    (dot (normal θ) T.a = S ∨ dot (normal θ) T.b = S) := by
  rcases h with l | r
  · exact ⟨⟨l.c.le.trans (sub_le_self _ H_pos.le),l.a.le,l.b.le⟩,l.b,Or.inr l.a⟩
  · exact ⟨⟨r.b.le,r.c.le.trans (sub_le_self _ H_pos.le),r.a.le⟩,r.a,Or.inl r.b⟩

theorem SideFrame.plus (f : SideFrame T φ A z) :
    AllV T (fun p => dot (normal (φ+2*π/3)) p ≤ -A/2+H*(1/2+z)) ∧
    dot (normal (φ+2*π/3)) T.c = -A/2+H*(1/2+z) ∧
    (dot (normal (φ+2*π/3)) T.a = -A/2+H*(1/2+z) ∨
     dot (normal (φ+2*π/3)) T.b = -A/2+H*(1/2+z)) :=
  rotated_support f.rotatePlus

theorem SideFrame.minus (f : SideFrame T φ A z) :
    AllV T (fun p => dot (normal (φ-2*π/3)) p ≤ -A/2+H*(1/2-z)) ∧
    dot (normal (φ-2*π/3)) T.c = -A/2+H*(1/2-z) ∧
    (dot (normal (φ-2*π/3)) T.a = -A/2+H*(1/2-z) ∨
     dot (normal (φ-2*π/3)) T.b = -A/2+H*(1/2-z)) :=
  rotated_support f.rotateMinus

private theorem SideFrame.orient_scale (f : SideFrame T φ A z) {m : Point} {k : ℝ}
    (hm : m ≠ (0,0)) (ha : dot m T.a = k) (hb : dot m T.b = k) (hc : dot m T.c ≤ k) :
    ∃ r : ℝ, 0 < r ∧ k = r*A ∧ ∀ p : Point, dot m p = r * dot (normal φ) p := by
  obtain ⟨r,hr,proj⟩ := f.orient hm (ha.trans hb.symm) (hc.trans ha.ge)
  exact ⟨r, hr, by rw [← ha, proj T.a, f.a], proj⟩

/-- Classify a weak supporting line touching any two vertices, retaining
its arbitrary positive scale. No choice of an orientation tag is needed. -/
theorem SideFrame.orient_any (f : SideFrame T φ A z) {m : Point} {k : ℝ}
    (hm : m ≠ (0,0)) (hu : AllV T (fun p => dot m p ≤ k))
    (he : (dot m T.a = k ∧ dot m T.b = k) ∨ (dot m T.b = k ∧ dot m T.c = k) ∨
      (dot m T.c = k ∧ dot m T.a = k)) :
    ∃ r : ℝ, 0 < r ∧
      ((k = r*A ∧ ∀ p : Point, dot m p = r * dot (normal φ) p) ∨
       (k = r*(-A/2+H*(1/2+z)) ∧ ∀ p : Point, dot m p = r * dot (normal (φ+2*π/3)) p) ∨
       (k = r*(-A/2+H*(1/2-z)) ∧ ∀ p : Point, dot m p = r * dot (normal (φ-2*π/3)) p)) := by
  rcases he with ⟨ha,hb⟩ | ⟨hb,hc⟩ | ⟨hc,ha⟩
  · obtain ⟨r,hr,h⟩ := f.orient_scale hm ha hb hu.2.2
    exact ⟨r,hr,Or.inl h⟩
  · rcases f.rotations with ⟨plus,_⟩ | ⟨_,minus⟩
    · obtain ⟨r,hr,h⟩ := plus.orient_scale hm hb hc hu.1
      exact ⟨r,hr,Or.inr (Or.inl h)⟩
    · obtain ⟨r,hr,h⟩ := minus.orient_scale hm hb hc hu.1
      exact ⟨r,hr,Or.inr (Or.inr h)⟩
  · rcases f.rotations with ⟨_,minus⟩ | ⟨plus,_⟩
    · obtain ⟨r,hr,h⟩ := minus.orient_scale hm hc ha hu.2.1
      exact ⟨r,hr,Or.inr (Or.inr h)⟩
    · obtain ⟨r,hr,h⟩ := plus.orient_scale hm hc ha hu.2.1
      exact ⟨r,hr,Or.inr (Or.inl h)⟩

end TrianglePacking
