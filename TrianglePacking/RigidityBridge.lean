import TrianglePacking.RigidityAngles
import TrianglePacking.ClosedGap

/-! # Classification of a pair at the optimal radius -/
noncomputable section
namespace TrianglePacking.ThreeLower.Rigidity
open Real
variable {a b : Pose}

private theorem signed_end (p : Primary a b) (ha : a.x = t) (hb : b.x = 0)
    (hz : |b.z| = 1/2-q₃) (hs : |sin (b.u-a.u)| = H) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ sin (b.u-a.u) = s*H ∧ b.z = s*(q₃-1/2) := by
  unfold Primary Pose.Below at p
  rw [sin_swap a.u, neg_neg, ha, hb] at p
  rcases le_total 0 (sin (b.u-a.u)) with pos | neg
  · rw [abs_of_nonneg pos] at hs
    rw [hs] at p
    refine ⟨1,Or.inl rfl,by simpa using hs,?_⟩
    have hz' : b.z + 1/2 ≤ q₃ := by
      apply le_of_mul_le_mul_right _ H_pos
      unfold t at p
      linarith only [p.2.1]
    linarith only [hz,hz',neg_abs_le b.z]
  · rw [abs_of_nonpos neg] at hs
    have he : sin (b.u-a.u) = -H := by linarith
    rw [he] at p
    refine ⟨-1,Or.inr rfl,by simpa using he,?_⟩
    have hz' : 1/2 - b.z ≤ q₃ := by
      apply le_of_mul_le_mul_right _ H_pos
      unfold t at p
      linarith only [p.1]
    linarith only [hz,hz',le_abs_self b.z]

private theorem primary_choice (ha : a.Fits R₃) (hb : b.Fits R₃)
    (p : Primary a b) : Choice a b := by
  rcases closedGap ha hb p with h | ⟨xa,xb,z,h⟩
  · exact Or.inl (Or.inl ⟨p,Or.inl h⟩)
  have hs : |sin (b.u-a.u)| = H := by
    rw [← supplement_sin, supplement_symm]
    rcases h with h | h
    · rw [h,sin60]
    · rw [h,show 2*π/3 = π-π/3 by ring,sin_pi_sub,sin60]
  have hd := signed_end p xa xb z hs
  have co := supplement_cos a.u b.u
  rw [cos_swap a.u] at co
  rcases h with h | h
  · rw [h,cos_pi_div_three] at co
    exact Or.inl (Or.inl ⟨p,Or.inr ⟨xa,xb,by linarith only [co],hd⟩⟩)
  · rw [h,show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at co
    exact Or.inr (Or.inl ⟨xa,xb,by linarith only [co],hd⟩)

/-- A secondary side has support at least t. Separation therefore
forces equality, a depth-t partner and antipodal separating normals. -/
private theorem secondary_geometry (ha : a.Fits R₃) (hb : b.Fits R₃)
    {u z : ℝ} (hz : -|a.z| ≤ z)
    (h : b.Below (-cos u) (-sin u) (-(a.x/2+H*(1/2+z)))) :
    b.x = t ∧ a.x = 0 ∧ z = q₃-1/2 ∧ cos u = -1 ∧ sin u = 0 := by
  have lo : -cos u ≤ 1 := by linarith only [neg_one_le_cos u]
  have fl := closedFloor hb h lo
  have ch : a.x/2 + H*(1/2-|a.z|) ≤ b.x := by
    linarith only [fl,mul_le_mul_of_nonneg_left hz H_pos.le]
  obtain ⟨xb,xa,zz⟩ := closedSecondary ha hb ch
  have he : z = q₃-1/2 := by
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ H_pos
      rw [xb,xa] at fl
      unfold t at fl
      linarith only [fl]
    · linarith only [zz,hz]
  have eq : cos u = -1 := by
    have m := h.endpoints
    rw [he,xa,xb] at m
    have eqt : H*q₃ = t := rfl
    have ht : 0 < t := by linarith only [t_bounds.1]
    have lm := mul_nonneg (closedPositive hb).le (abs_nonneg (-sin u))
    apply le_antisymm _ (neg_one_le_cos u)
    apply le_of_mul_le_mul_left _ ht
    linarith only [m,eqt,lm]
  refine ⟨xb,xa,he,eq,?_⟩
  have sc := sin_sq_add_cos_sq u
  rw [eq] at sc
  nlinarith only [sc]

theorem Choice.swap (h : Choice a b) : Choice b a := by
  rcases h with h | h | h
  · exact Or.inl h.swap
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem cut_choice (ha : a.Fits R₃) (hb : b.Fits R₃)
    (cut : a.Cuts b) : Choice a b := by
  have cp : cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
  have sp : sin (2*π/3) = H := by
    rw [show 2*π/3 = π-π/3 by ring,sin_pi_sub,sin60]
  rcases cut with p | p | p
  · exact primary_choice ha hb p
  · obtain ⟨xb,xa,z,co,si⟩ := secondary_geometry ha hb (neg_abs_le a.z) p
    right; right
    have eq : a.u-b.u = (a.u+2*π/3-b.u)-2*π/3 := by ring
    refine ⟨xb,xa,?_,1,Or.inl rfl,?_,by linarith only [z]⟩
    · rw [eq,cos_sub,co,si,cp]; ring
    · rw [eq,sin_sub,co,si,sp]; ring
  · rw [show 1/2-a.z = 1/2+(-a.z) by ring] at p
    obtain ⟨xb,xa,z,co,si⟩ := secondary_geometry ha hb (neg_le_neg (le_abs_self a.z)) p
    right; right
    have eq : a.u-b.u = (a.u-2*π/3-b.u)+2*π/3 := by ring
    refine ⟨xb,xa,?_, -1,Or.inr rfl,?_,by linarith only [z]⟩
    · rw [eq,cos_add,co,si,cp]; ring
    · rw [eq,sin_add,co,si,sp]; ring

theorem pair_choice (ha : a.Fits R₃) (hb : b.Fits R₃)
    (h : a.Apart b) : Choice a b := by
  rcases h with h | h
  · exact cut_choice ha hb h
  · exact (cut_choice hb ha h).swap

end TrianglePacking.ThreeLower.Rigidity
