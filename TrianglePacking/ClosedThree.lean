import TrianglePacking.ClosedGap

/-!
# Excluding an interior triangle at the critical radius

Both exterior triangles must be at positive depth to separate from a
triangle containing the center in its interior. This rules out every
equality case in the closed-disk separation estimates. The sector
bounds from the strict-radius proof then give the same span obstruction.
-/

noncomputable section
namespace TrianglePacking.ThreeLower
open Real

variable {e f : Pose} {i : Core} {r s α β : ℝ}

private structure DiskContact (e : Pose) (r α : ℝ) : Prop where
  fits : e.Fits R₃
  pos : 0 < r
  lo : 0 ≤ α
  turn : α*(1/2-|e.z|) ≤ e.x-r

private theorem mkContact (he : e.Fits R₃) (hp : 0 < r) (lo : 0 ≤ α) (hi : α ≤ π)
    (test : r+(1/2-|e.z|)*sin α ≤ e.x*cos α) : DiskContact e r α := by
  have pos := closedPositive he
  refine ⟨he,hp,lo,?_⟩
  have hc : α < π/2 := by
    by_contra! ge
    have hc := cos_nonpos_of_pi_div_two_le_of_le ge (by linarith [pi_pos])
    linarith only [hp,test,mul_nonpos_of_nonneg_of_nonpos e.hx hc,
      mul_nonneg pos.le (sin_nonneg_of_nonneg_of_le_pi lo hi)]
  have cp := cos_pos_of_mem_Ioo (show α ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hc⟩)
  have hu := Real.le_tan lo hc
  rw [tan_eq_sin_div_cos, le_div_iff₀ cp] at hu
  apply le_of_mul_le_mul_right _ cp
  nlinarith only [test, mul_le_mul_of_nonneg_left hu pos.le,
    mul_le_mul_of_nonneg_left (cos_le_one α) hp.le]

private theorem getContact (ei : i.Apart e) (he : e.Fits R₃) :
    ∃ z k : ℝ, Sector i.a i.b i.c z k ∧ DiskContact e k |e.u-z| := by
  obtain ⟨z,k,hk,hz,hπ,hb⟩ := ei
  refine ⟨z,k,hz,mkContact he hk (abs_nonneg _) hπ ?_⟩
  rw [abs_sub_comm e.u z] at hπ ⊢
  have hs := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hπ
  have hh := hb.endpoints
  rcases le_total 0 (z-e.u) with hp | hn
  · rw [abs_of_nonneg hp] at hs ⊢
    rw [abs_of_nonneg hs] at hh
    linarith only [hh]
  · rw [abs_of_nonpos hn,sin_neg] at hs
    rw [abs_of_nonpos hn,sin_neg,cos_neg]
    rw [abs_of_nonpos (by linarith only [hs] : sin (z-e.u) ≤ 0)] at hh
    linarith only [hh]

private theorem DiskContact.support (h : DiskContact e r α) : r ≤ e.x := by
  linarith only [h.turn,mul_nonneg h.lo (closedPositive h.fits).le]

private theorem DiskContact.cap (h : DiskContact e r α) : α ≤ 2/9 := by
  apply le_of_mul_le_mul_right _ (closedPositive h.fits)
  linarith only [h.turn,closedSlope h.fits,h.pos]

private theorem cornerBound {a b : ℝ} (hb : 0 ≤ b)
    (ap : (H-b)^2 + (1/2 - (a+b/2)/H)^2 ≤ R₃^2) : t ≤ a + 5/2*b := by
  rw [radius_sq] at ap
  have tan : H*(-b) ≤ (1/2-q₃)*((a+b/2)/H-q₃) := by
    linarith only [ap, sq_nonneg b, sq_nonneg ((a+b/2)/H-q₃)]
  have u := mul_le_mul_of_nonneg_right tan H_pos.le
  have hv : (1/2-q₃)*((a+b/2)/H-q₃)*H = (1/2-q₃)*(a+b/2-t) := by
    unfold t
    rw [mul_assoc,sub_mul ((a+b/2)/H) q₃ H,div_mul_cancel₀ _ H_pos.ne',mul_comm q₃ H]
  rw [hv, show H * -b * H = -(H^2)*b by ring, H_sq] at u
  apply le_of_mul_le_mul_left _ (show 0 < 1/2-q₃ by linarith [q₃_bounds.2])
  nlinarith only [u, mul_nonneg hb (show 0 ≤ 2*(1/2-q₃) - 3/4 by linarith [q₃_bounds.2])]

private theorem DiskContact.budget {a : ℝ} (h : DiskContact e r α)
    (ha : 0 < a) (har : a ≤ r) :
    (α+2*(r-a))*t ≤ 2/9*(t-a) ∧ (α+2*(r-a)) ≤ 10*(e.x-a) := by
  let d := α+2*(r-a)
  have hd : 0 ≤ d := by unfold d; linarith [h.lo]
  have h₁ : d * (1/2-|e.z|) ≤ e.x - a := by
    unfold d
    nlinarith only [h.turn,mul_le_mul_of_nonneg_left
      (sub_le_self (1/2:ℝ) (abs_nonneg e.z)) (sub_nonneg.mpr har)]
  have h₂ : d ≤ 2/9 := by
    apply le_of_mul_le_mul_right _ (closedPositive h.fits)
    linarith only [h₁,ha,closedSlope h.fits]
  constructor
  · change d*t ≤ _
    nlinarith only [h₁, mul_le_mul_of_nonneg_left (closedSlope h.fits).le hd,
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (closedDepth h.fits))]
  · change d ≤ _
    nlinarith only [h₁, mul_le_mul_of_nonneg_left
      (show 0.1 ≤ 1/2-|e.z| by linarith [closedEndpoint h.fits,q₃_bounds.1,e.hx]) hd]

private theorem deficitBudget {a b : ℝ} (pa : 0 < a) (pb : 0 < b)
    (h₃ : t ≤ a+5/2*b) (h₄ : t ≤ b+5/2*a)
    (h : DiskContact e r α) (k : DiskContact f s β) (ha : a ≤ r) (hb : b ≤ s) :
    α+2*(r-a)+(β+2*(s-b)) ≤ deficit f.x := by
  have h₁ := h.budget pa ha
  have h₂ := k.budget pb hb
  have ht : 0 < t := by linarith [t_bounds.1]
  apply le_min
  · have hs : α+2*(r-a) ≤ 10*b := by
      apply le_of_mul_le_mul_right _ ht
      nlinarith only [h₁.1,h₃,mul_le_mul_of_nonneg_left t_bounds.1.le pb.le,pb]
    linarith only [hs,h₂.2]
  · apply le_of_mul_le_mul_right _ ht
    linarith only [h₁.1,h₂.1,h₃,h₄,ht]

private theorem closedNoInterior {a b c θ z w : ℝ} (pa : 0 < a) (pb : 0 < b)
    (ac : a ≤ c) (bc : b ≤ c) (total : a+b+c = H)
    (ca : t ≤ a+5/2*b) (cb : t ≤ b+5/2*a) (hang : θ < π/3-deficit f.x)
    (hz : Sector a b c z r) (hw : Sector a b c w s)
    (h : DiskContact e r α) (k : DiskContact f s β)
    (span : π-θ ≤ w-z+α+β) : False := by
  have hp := Real.pi_gt_three
  have hc : H ≤ 3*c := by linarith only [total,ac,bc]
  have hcpos : 0 < c := pa.trans_le ac
  have hl := hz.escape pa hc (h.support.trans (closedDepth h.fits))
  have hr := hw.reverse.escape pb hc (k.support.trans (closedDepth k.fits))
  have hgap : 2*π/3 < w-z + 4/9 := by
    linarith only [hang,span,h.cap,k.cap,deficit_nonneg f.hx]
  have ha := hz.near pa pb hcpos hl (by linarith)
  have hb := hw.reverse.near pb pa hcpos hr (by linarith)
  have hcl : H-2*t ≤ c := by
    linarith only [ha,hb,total,h.support,k.support,closedDepth h.fits,closedDepth k.fits]
  have v := hz.drift pa hcl hl ha
  have u := hw.reverse.drift pb hcl hr hb
  linarith only [v,u,deficitBudget pa pb ca cb h k ha hb,span,hang]

private theorem interiorCut (i : Core) (e f : Pose) (hi : i.Fits R₃)
    (he : e.Fits R₃) (hf : f.Fits R₃) (ei : i.Apart e) (fi : i.Apart f)
    (sep : e.Cuts f) : False := by
  obtain ⟨z,a,hz,ha⟩ := getContact ei he
  obtain ⟨w,b,hw,hb⟩ := getContact fi hf
  have ex := ha.pos.trans_le ha.support
  have fx := hb.pos.trans_le hb.support
  have hang : supplement e.u f.u < π/3 - deficit f.x := by
    rcases sep with h | h | h
    · exact (closedGap he hf h).resolve_right (fun eq => fx.ne' eq.2.1)
    · have k := closedFloor hf h (neg_le.mpr (by simpa using neg_one_le_cos (e.u+2*π/3-f.u)))
      have le : e.x/2 + H*(1/2-|e.z|) ≤ f.x := by
        linarith only [k,mul_le_mul_of_nonneg_left (neg_abs_le e.z) H_pos.le]
      exact (ex.ne' (closedSecondary he hf le).2.1).elim
    · have k := closedFloor hf h (neg_le.mpr (by simpa using neg_one_le_cos (e.u-2*π/3-f.u)))
      have le : e.x/2 + H*(1/2-|e.z|) ≤ f.x := by
        linarith only [k,mul_le_mul_of_nonneg_left (le_abs_self e.z) H_pos.le]
      exact (ex.ne' (closedSecondary he hf le).2.1).elim
  have ca := cornerBound i.hb.le hi.1
  have cb := cornerBound i.ha.le hi.2.1
  have hs := supplement_span e.u f.u z w
  rcases le_total z w with pos | neg
  · rw [abs_of_nonneg (sub_nonneg.mpr pos)] at hs
    exact closedNoInterior i.ha i.hb i.ac i.bc i.total ca cb hang hz hw ha hb hs
  · rw [abs_of_nonpos (sub_nonpos.mpr neg)] at hs
    exact closedNoInterior i.hb i.ha i.bc i.ac (by linarith only [i.total]) cb ca hang
      hz.reverse hw.reverse ha hb (by linarith only [hs])

/-- At the optimal radius no triangle can contain the center in its interior. -/
theorem closedCentral (i : Core) (e f : Pose) (hi : i.Fits R₃)
    (he : e.Fits R₃) (hf : f.Fits R₃) (ei : i.Apart e) (fi : i.Apart f)
    (ef : e.Apart f) : False := by
  rcases ef with h | h
  · exact interiorCut i e f hi he hf ei fi h
  · exact interiorCut i f e hi hf he fi ei h

end TrianglePacking.ThreeLower
