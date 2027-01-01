import TrianglePacking.RigidityAngles

/-! # Signed geometry of the last triangle
After an exceptional pair A,C the principal normal of B can only move
along a 60-degree arc. Its deviation from the direction opposite C
is exactly the angle lost at the other end of the arc. -/
noncomputable section
namespace TrianglePacking.ThreeLower.Rigidity
open Real

variable {a b c : Pose} {s : ℝ}

theorem arc_span (ac : Limit a c (1/2)) (ab : Ordinary a b) (bc : Ordinary b c)
    (hs : s = 1 ∨ s = -1) (sc : sin (c.u-a.u) = s*H) :
    supplement b.u c.u ≤ π/3 ∧
    sin (b.u-c.u) = s*sin (supplement b.u c.u) ∧
    supplement a.u b.u + supplement b.u c.u = π/3 := by
  have hπ := pi_pos
  have lo := (supplement_range b.u c.u).1
  have hi : supplement b.u c.u ≤ π/3 := by
    by_contra! rev
    have v := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/3 by linarith)
      (supplement_range _ _).2 rev
    rw [cos_pi_div_three,supplement_cos,cos_swap b.u] at v
    linarith only [bc.cosine,v]
  have rot : cos (b.u-a.u) =
      cos (b.u-c.u)*(1/2) - sin (b.u-c.u)*(s*H) := by
    rw [show b.u-a.u = (b.u-c.u)+(c.u-a.u) by ring, cos_add, ac.angle, sc]
  have sign : sin (b.u-c.u) = s*sin (supplement b.u c.u) := by
    rw [supplement_sin]
    have aux : 0 ≤ s*sin (b.u-c.u) := by
      apply le_of_mul_le_mul_right _ H_pos
      linarith only [ab.cosine,rot,neg_one_le_cos (b.u-c.u)]
    rcases hs with rfl | rfl
    · rw [abs_of_nonneg (show 0 ≤ sin (b.u-c.u) by linarith only [aux]),one_mul]
    · rw [abs_of_nonpos (show sin (b.u-c.u) ≤ 0 by linarith only [aux])]
      ring
  refine ⟨hi,sign,?_⟩
  apply eq_sub_iff_add_eq.mp
  apply injOn_cos ⟨(supplement_range _ _).1,(supplement_range _ _).2⟩
    ⟨by linarith only [hi], by linarith only [lo,hπ]⟩
  rw [supplement_cos,cos_swap a.u,rot,sign,cos_sub (π/3) (supplement b.u c.u),sin60,cos_pi_div_three,
    supplement_cos]
  rcases hs with rfl | rfl <;> ring

theorem deviation_lower (ac : Limit a c (1/2)) (ab : Ordinary a b) (h : b.x ≤ t)
    (span : supplement a.u b.u + supplement b.u c.u = π/3) :
    deficit b.x ≤ supplement b.u c.u := by
  have mono : deficit b.x ≤ deficit a.x := by
    unfold deficit
    apply min_le_min _ le_rfl
    linarith only [h,ac.deep]
  rcases ab.bound with v | v <;> linarith only [mono,span,v]

/-- Once the deviation is zero the 120-degree pair forces the remaining
offset and depth. All three charts are now determined. -/
theorem last_offset (ac : Limit a c (1/2)) (ab : Ordinary a b)
    (_hs : s = 1 ∨ s = -1) (sc : sin (c.u-a.u) = s*H)
    (hsin : sin (b.u-c.u) = s*sin (supplement b.u c.u))
    (hw : supplement b.u c.u = 0) :
    b.x = 0 ∧ cos (b.u-a.u) = -(1/2) ∧ sin (b.u-a.u) = -(s*H) ∧
    b.z = s*(1/2-q₃) := by
  have hc := supplement_cos b.u c.u
  rw [hw,cos_zero] at hc
  have co : cos (b.u-c.u) = -1 := by linarith only [hc]
  rw [hw,sin_zero,mul_zero] at hsin
  have eq : b.u-a.u = (b.u-c.u)+(c.u-a.u) := by ring
  have x : cos (b.u-a.u) = -(1/2) := by
    rw [eq,cos_add,co,hsin,ac.angle]; ring
  have y : sin (b.u-a.u) = -(s*H) := by
    rw [eq,sin_add,co,hsin,sc]; ring
  rcases ab.at_limit x.ge with h | h
  · obtain ⟨r,_,hr,zz⟩ := h.turn
    have rs : r = -s := by
      apply mul_right_cancel₀ H_pos.ne'
      linarith only [hr,y]
    exact ⟨h.zero,x,y,by rw [zz,rs]; ring⟩
  · linarith only [h.zero,ac.deep,t_bounds.1]

end TrianglePacking.ThreeLower.Rigidity
