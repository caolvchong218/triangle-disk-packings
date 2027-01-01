import TrianglePacking.ThreeModel

/-! # Angular rigidity of the three exterior triangles

We retain the sign of the short endpoint at equality. This is needed to
rule out two exceptional pairs sharing the same shallow triangle.
-/
noncomputable section
namespace TrianglePacking.ThreeLower.Rigidity
open Real

variable {a b c : Pose} {d : ℝ}

def Primary (a b : Pose) : Prop :=
  b.Below (-cos (a.u-b.u)) (-sin (a.u-b.u)) a.x

/-- The deep triangle is first. The signed sine fixes the endpoint
facing it. The cosine is 1/2 at a 60° gap and -1/2 at a 120° gap. -/
structure Limit (a b : Pose) (d : ℝ) : Prop where
  deep : a.x = t
  zero : b.x = 0
  angle : cos (b.u-a.u) = d
  turn : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ sin (b.u-a.u) = s*H ∧ b.z = s*(q₃-1/2)

def Regular (a b : Pose) : Prop :=
  Primary a b ∧ (supplement a.u b.u < π/3 - deficit b.x ∨ Limit a b (-(1/2)))

def Ordinary (a b : Pose) : Prop := Regular a b ∨ Regular b a

def Choice (a b : Pose) : Prop := Ordinary a b ∨ Limit a b (1/2) ∨ Limit b a (1/2)

theorem cos_swap (x y : ℝ) : cos (x-y) = cos (y-x) := by
  rw [← neg_sub y x, cos_neg]

theorem sin_swap (x y : ℝ) : sin (x-y) = -sin (y-x) := by
  rw [← neg_sub y x, sin_neg]

theorem Ordinary.swap (h : Ordinary a b) : Ordinary b a := Or.symm h

theorem Regular.cosine (h : Regular a b) :
    cos (b.u-a.u) < -(1/2) ∨ Limit a b (-(1/2)) := by
  rcases h.2 with h | h
  · left
    have hh := cos_lt_cos_of_nonneg_of_le_pi (supplement_range a.u b.u).1
      (show π/3 ≤ π by linarith [pi_pos])
      (show supplement a.u b.u < π/3 by linarith [deficit_nonneg b.hx])
    rw [supplement_cos,cos_pi_div_three,cos_swap a.u] at hh
    linarith only [hh]
  · exact Or.inr h

theorem Ordinary.cosine (h : Ordinary a b) : cos (b.u-a.u) ≤ -(1/2) := by
  rcases h with h | h
  · exact h.cosine.elim le_of_lt (fun k => k.angle.le)
  · rw [cos_swap]
    exact h.cosine.elim le_of_lt (fun k => k.angle.le)

theorem Ordinary.at_limit (h : Ordinary a b) (he : -(1/2) ≤ cos (b.u-a.u)) :
    Limit a b (-(1/2)) ∨ Limit b a (-(1/2)) := by
  rcases h with h | h
  · exact Or.inl (h.cosine.resolve_left (not_lt.mpr he))
  · rw [cos_swap] at he
    exact Or.inr (h.cosine.resolve_left (not_lt.mpr he))

theorem Ordinary.bound (h : Ordinary a b) :
    supplement a.u b.u ≤ π/3 - deficit b.x ∨
    supplement a.u b.u ≤ π/3 - deficit a.x := by
  have aux {e f : Pose} (p : Regular e f) :
      supplement e.u f.u ≤ π/3 - deficit f.x := by
    rcases p.2 with h | h
    · exact h.le
    rw [h.zero, show deficit 0 = 0 by unfold deficit; norm_num, sub_zero]
    by_contra! hh
    have k := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/3)
      (supplement_range _ _).2 hh
    rw [supplement_cos,cos_pi_div_three,cos_swap e.u,h.angle] at k
    norm_num at k
  rcases h with h | h
  · exact Or.inl (aux h)
  · rw [supplement_symm]
    exact Or.inr (aux h)

theorem Choice.bound (h : Choice a b) : cos (b.u-a.u) ≤ 1/2 := by
  rcases h with h | h | h
  · linarith only [h.cosine]
  · exact h.angle.le
  · rw [cos_swap]; exact h.angle.le

/-- Three ordinary gaps can fit only if all three equal 120°. This
would require alternating depths 0,t on an odd cycle. -/
theorem impossible (ab : Ordinary a b) (bc : Ordinary b c) (ca : Ordinary c a) : False := by
  have sum : -(3/2) ≤ cos (b.u-a.u) + cos (c.u-b.u) + cos (a.u-c.u) := by
    simp only [cos_sub]
    nlinarith only [cos_sq_add_sin_sq a.u,cos_sq_add_sin_sq b.u,cos_sq_add_sin_sq c.u,
      sq_nonneg (cos a.u + cos b.u + cos c.u),sq_nonneg (sin a.u + sin b.u + sin c.u)]
  have h := ab.at_limit (by linarith [bc.cosine,ca.cosine])
  have k := bc.at_limit (by linarith [ab.cosine,ca.cosine])
  have l := ca.at_limit (by linarith [ab.cosine,bc.cosine])
  rcases h with h | h <;> rcases k with k | k <;> rcases l with l | l <;>
    linarith only [h.deep,h.zero,k.deep,k.zero,l.deep,l.zero,t_bounds.1]

/-- Two exceptional pairs cannot share their deep triangle. -/
private theorem deep_twice (ac : Limit a c (1/2)) (ab : Limit a b (1/2))
    (bc : Choice b c) : False := by
  have low : -(1/2) ≤ cos (c.u-b.u) := by
    obtain ⟨s,hs,sc,_⟩ := ac.turn
    obtain ⟨r,hr,sb,_⟩ := ab.turn
    rw [show c.u-b.u = (c.u-a.u)-(b.u-a.u) by ring, cos_sub,ac.angle,ab.angle,sc,sb]
    rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> nlinarith only [H_sq]
  rcases bc with h | h | h
  · rcases h.at_limit low with g | g <;> linarith only [ab.zero,ac.zero,g.deep,t_bounds.1]
  · linarith only [ab.zero,h.deep,t_bounds.1]
  · linarith only [ac.zero,h.deep,t_bounds.1]

/-- Two exceptional pairs cannot share their shallow triangle either. -/
private theorem shallow_twice (ac : Limit a c (1/2)) (bc : Limit b c (1/2))
    (ab : Choice a b) : False := by
  obtain ⟨s,hs,sc,zc⟩ := ac.turn
  obtain ⟨r,_,sb,zb⟩ := bc.turn
  have sr : s = r := mul_right_cancel₀ (show q₃-1/2 ≠ 0 by linarith [q₃_bounds.2])
    (zc.symm.trans zb)
  subst r
  have k := ab.bound
  rw [show b.u-a.u = (c.u-a.u)-(c.u-b.u) by ring,cos_sub,ac.angle,bc.angle,sc,sb] at k
  rcases hs with rfl | rfl <;> nlinarith only [k,H_sq]

theorem other_pairs (ac : Limit a c (1/2)) (ab : Choice a b) (bc : Choice b c) :
    Ordinary a b ∧ Ordinary b c := by
  constructor
  · rcases ab with h | h | h
    · exact h
    · exact (deep_twice ac h bc).elim
    · linarith only [h.zero,ac.deep,t_bounds.1]
  · rcases bc with h | h | h
    · exact h
    · exact (shallow_twice ac h ab).elim
    · linarith only [h.deep,ac.zero,t_bounds.1]

end TrianglePacking.ThreeLower.Rigidity
