import TrianglePacking.Classify
import TrianglePacking.CoreSector
import TrianglePacking.CentralCut

/-! From Cartesian separation to the central and exterior charts. -/
noncomputable section
namespace TrianglePacking.Charts
open Real ThreeLower

variable {T U : Tri} {β θ z k r : ℝ} {i j : Core} {e : Pose}

theorem above_opposite (h : Beyond T (θ+π) k) :
    AllV T (fun p => dot (normal θ) p ≤ -k) := by
  simp only [Beyond,AllV,normal,dot,cos_add_pi,sin_add_pi] at h ⊢
  exact ⟨by linarith only [h.1],by linarith only [h.2.1],by linarith only [h.2.2]⟩

theorem Central.positive (f : Central T β i)
    (h : AllV T (fun p => dot (normal θ) p ≤ k)) : 0 < k := by
  obtain ⟨x,l,u,eq⟩ := lift_angle (-(2*π/3)) (θ-β)
  have hh : normal (β+x) = normal θ := by
    rw [add_comm β,shift eq, sub_add_cancel]
  rw [← hh] at h
  exact sector_pos (i := i) (f.sector l (by linarith) h)

theorem Central.negative (f : Central T β i) (h : Beyond T θ k) : k < 0 := by
  have h' : Beyond T (θ-π+π) k := by rwa [sub_add_cancel]
  exact neg_pos.mp (f.positive (above_opposite h'))

private theorem normalized (h : Sep T U) :
    ∃ θ k : ℝ, AllV T (fun p => dot (normal θ) p ≤ k) ∧ Beyond U θ k := by
  obtain ⟨m,nz,d,ha,hb⟩ := h
  have hp : 0 < m.1^2 + m.2^2 := by
    by_contra! bad
    apply nz
    apply Prod.ext
    · change m.1 = 0
      nlinarith [sq_nonneg m.2]
    · change m.2 = 0
      nlinarith [sq_nonneg m.1]
  let l := Real.sqrt (m.1^2 + m.2^2)
  have hl : 0 < l := Real.sqrt_pos.mpr hp
  have ls : l^2 = m.1^2 + m.2^2 := Real.sq_sqrt hp.le
  have hn : dot (m.1/l,m.2/l) (m.1/l,m.2/l) = 1 := by
    simp only [dot,← sq,div_pow,← add_div,← ls,div_self (pow_ne_zero 2 hl.ne')]
  obtain ⟨u,hu⟩ := exists_frame_angle _ hn
  have hd : ∀ p, dot (normal u) p = dot m p/l := by
    intro p
    rw [hu]
    simp only [dot,div_mul_eq_mul_div, add_div]
  refine ⟨u,d/l,?_,?_⟩
  · simp only [AllV,hd,div_le_div_iff_of_pos_right hl]
    exact ha
  · simp only [Beyond,AllV,hd,div_le_div_iff_of_pos_right hl]
    exact hb

theorem centers_disjoint (a : Contains T) (b : Contains U) (s : Sep T U) : False := by
  obtain ⟨_,_,f⟩ := a
  obtain ⟨_,_,g⟩ := b
  obtain ⟨_,_,ha,hb⟩ := normalized s
  exact (f.positive ha).not_ge (g.negative hb).le

theorem Exterior.below (f : Exterior T β e) (h : Beyond T (β+z) k) :
    e.Below (cos (z-e.u)) (sin (z-e.u)) (-k) := by
  have hh := (Chart.test f (β+z) (fun r => k ≤ r)).mp h
  rw [show β+z-(β+e.u+π) = z-e.u-π by ring,cos_sub_pi,sin_sub_pi] at hh
  exact ⟨by linarith only [hh.2.1],by linarith only [hh.1],by linarith only [hh.2.2]⟩

/-- Give each exterior azimuth its own nearest lift to the separating
line, retaining the same global origin and rotation. -/
theorem along_center (f : Central T β i) (o : Outside U) (s : Sep T U) :
    ∃ e : Pose, Exterior U β e ∧ i.Apart e := by
  obtain ⟨θ,k,h,b⟩ := normalized s
  obtain ⟨z,lo,hi,eq⟩ := lift_angle (-(2*π/3)) (θ-β)
  have hh : normal (β+z) = normal θ := by
    rw [add_comm β,shift eq,sub_add_cancel]
  have h₁ : AllV T (fun p => dot (normal (β+z)) p ≤ k) := by rwa [hh]
  have h₂ : Beyond U (β+z) k := by unfold Beyond; rw [hh]; exact b
  obtain ⟨a,g⟩ := o
  obtain ⟨d,gd,l,u⟩ := g.recenter β (z-π)
  exact ⟨d,gd,z,k,f.positive h,f.sector lo (by linarith) h₁,
    abs_le.mpr ⟨by linarith,by linarith⟩,gd.below h₂⟩

/-- For four triangles the common lift is fixed. Test the three central
sides or the principal exterior side. The other two exterior sides have
strictly positive supports for any radius below one. -/
theorem central_cut (f : Central T β i) (g : Exterior U β e) (s : Sep T U)
    (lo : -(2*π/3) ≤ e.u) (hi : e.u ≤ 4*π/3) (fit : e.Fits r)
    (small : r^2 < 1) : FourLocal.CentralCut i e := by
  obtain ⟨v,x,hb,hc⟩ := f
  rcases chart_separate x g s with h | h
  · rcases h with a | b | c
    · left
      apply g.below
      rwa [add_zero]
    · right; left
      rw [hb]; exact g.below b
    · right; right; left
      rw [hc]
      apply g.below
      rwa [← sub_eq_add_neg]
  · have hz : e.z^2 < 1/4 := by
      nlinarith only [fit.2.2,small,H_sq,mul_nonneg H_pos.le e.hx,sq_nonneg e.x]
    have cf : Central T β i := ⟨v,x,hb,hc⟩
    rcases h with a | b | c
    · right; right; right
      apply cf.sector lo hi
      simpa only [neg_neg] using above_opposite a
    · have pos : 0 < 1/2+e.z := by nlinarith
      have neg := cf.negative b
      unfold plus at neg
      linarith only [neg,e.hx,mul_pos H_pos pos]
    · have pos : 0 < 1/2-e.z := by nlinarith
      have neg := cf.negative c
      unfold minus at neg
      linarith only [neg,e.hx,mul_pos H_pos pos]

end TrianglePacking.Charts
