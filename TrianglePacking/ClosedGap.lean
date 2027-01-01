import TrianglePacking.ThreeModel

/-!
# The critical closed disk for three triangles

At the critical radius a weak separating projection may attain its
extremal value. The equalities below identify the two possible angles
and the endpoint data. All angles are in radians.
-/

noncomputable section
namespace TrianglePacking.ThreeLower
open Real

variable {e f : Pose}

theorem closedDepth (he : e.Fits R₃) : e.x ≤ t := by
  have h := he.2.2
  rw [R₃_eq, show H * (1+q₃) = H+t by unfold t; ring] at h
  by_contra! bad
  linarith only [h, sq_nonneg e.z, mul_pos (sub_pos.mpr bad)
    (show 0 < e.x+t+2*H by linarith [H_pos,t_bounds.1,e.hx])]

private theorem closedTangent {x p : ℝ}
    (h : (H+x)^2+(1/2-p)^2 ≤ R₃^2) : H*x ≤ (1/2-q₃)*(p-q₃) := by
  rw [radius_sq] at h
  linarith only [h, sq_nonneg x, sq_nonneg (p-q₃)]

theorem closedEndpoint (he : e.Fits R₃) : q₃ + 13/6*e.x ≤ 1/2-|e.z| := by
  have h := closedTangent (x := e.x) (p := 1/2-|e.z|)
    (by rw [sub_sub_cancel, sq_abs]; exact he.2.2)
  have hs : (1/2-q₃)*(13/6) ≤ H := by linarith only [H_bounds.1,q₃_bounds.1]
  apply le_of_mul_le_mul_left _ (show 0 < 1/2-q₃ by linarith [q₃_bounds.2])
  linarith only [h, mul_le_mul_of_nonneg_right hs e.hx]

theorem closedPositive (he : e.Fits R₃) : 0 < 1/2-|e.z| := by
  linarith only [closedEndpoint he, q₃_bounds.1, e.hx]

theorem closedSlope (he : e.Fits R₃) : 9/2 * e.x < 1/2 - |e.z| := by
  have hr : R₃ < 0.95353 := by
    rw [R₃_eq, mul_add, mul_one]
    change H + t < _
    linarith only [H_bounds.2,t_bounds.2]
  let z := (9/2)*(H+e.x) + |e.z|
  have hz : z^2 ≤ 85/4 * R₃^2 := by
    unfold z
    have ap : (H+e.x)^2 + |e.z|^2 ≤ R₃^2 := by rw [sq_abs]; exact he.2.2
    linarith only [ap,sq_nonneg ((H+e.x) - 9/2*|e.z|)]
  by_contra! rev
  have hl : 4.39709 ≤ z := by unfold z; linarith only [rev,H_bounds.1]
  linarith only [hz,pow_le_pow_left₀ (by norm_num) hl 2,
    mul_pos (sub_pos.mpr hr) (show 0 < 0.95353 + R₃ by linarith [radius_pos])]

theorem closedFloor {c s k : ℝ} (he : e.Fits R₃) (h : e.Below c s k)
    (hc : c ≤ 1) : -e.x ≤ k := by
  linarith only [h.endpoints, mul_le_mul_of_nonneg_left hc e.hx,
    mul_nonneg (closedPositive he).le (abs_nonneg s)]

/-- A secondary support can only be met by a triangle of maximal depth. -/
theorem closedSecondary (he : e.Fits R₃) (hf : f.Fits R₃)
    (le : e.x/2 + H*(1/2-|e.z|) ≤ f.x) :
    f.x = t ∧ e.x = 0 ∧ |e.z| = 1/2-q₃ := by
  have hq : q₃ ≤ 1/2-|e.z| := by linarith only [closedEndpoint he,e.hx]
  have ht : t ≤ H*(1/2-|e.z|) := mul_le_mul_of_nonneg_left hq H_pos.le
  have hf' := closedDepth hf
  refine ⟨by linarith only [ht,hf',le,e.hx], by linarith only [ht,hf',le,e.hx], ?_⟩
  have heq : H*(1/2-|e.z|) = H*q₃ := by
    change H*(1/2-|e.z|) = t
    linarith only [ht,hf',le,e.hx]
  linarith only [mul_left_cancel₀ H_pos.ne' heq]

private theorem closedTrig {d : ℝ} (hd : 0 ≤ d) (hb : d ≤ 0.32) :
    H - 0.64*d ≤ sin (π/3-d) ∧ cos (π/3-d) ≤ 0.78 := by
  rw [sin_sub,cos_sub,sin60,cos_pi_div_three]
  constructor
  · have hv : 1-0.16*d ≤ cos d := by
      linarith only [one_sub_sq_div_two_le_cos (x := d),
        mul_nonneg hd (sub_nonneg.mpr hb)]
    linarith only [mul_le_mul_of_nonneg_left hv H_pos.le, Real.sin_le hd,
      mul_nonneg hd (show 0 ≤ 0.875-H by linarith [H_bounds.2])]
  · have hh : sin d ≤ 0.32 := (Real.sin_le hd).trans hb
    linarith only [cos_le_one d,mul_le_mul_of_nonneg_left hh H_pos.le,H_bounds.2]

private theorem closedSine {θ d : ℝ} (hd : 0 ≤ d) (hb : d ≤ 0.32)
    (ha : π/3-d ≤ θ) (hc : θ ≤ 2*π/3) :
    H - 0.64*d ≤ sin θ ∧ cos θ ≤ 0.78 := by
  obtain ⟨s,c⟩ := closedTrig hd hb
  have hp := Real.pi_gt_three
  constructor
  · rcases le_total θ (π/2) with low | high
    · exact s.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) low ha)
    · rw [← sin_pi_sub θ]
      exact s.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith))
  · exact (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) ha).trans c

private theorem closedBig {θ : ℝ} (he : e.Fits R₃) (hf : f.Fits R₃)
    (h : -(H+f.x)*cos θ - |f.z| * sin θ ≤ e.x) (big : 2*π/3 ≤ θ) (hi : θ ≤ π) :
    e.x = t ∧ f.x = 0 ∧ |f.z| = 1/2-q₃ ∧ θ = 2*π/3 := by
  have hp := pi_pos
  have cp : cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*π/3) hi big
  rw [cp] at hc
  have hs : sin θ ≤ H := by
    rw [← sin_pi_sub θ, ← sin60]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have pos : 0 < H+f.x := add_pos_of_pos_of_nonneg H_pos f.hx
  have sy := mul_le_mul_of_nonneg_left hs (abs_nonneg f.z)
  have bnd : f.x/2 + H*(1/2-|f.z|) ≤ e.x := by
    linarith only [h,sy,mul_le_mul_of_nonneg_left hc pos.le]
  obtain ⟨eq,zero,endpt⟩ := closedSecondary hf he bnd
  refine ⟨eq,zero,endpt,le_antisymm ?_ big⟩
  by_contra! gt
  have lt := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*π/3) hi gt
  rw [cp] at lt
  rw [zero,endpt,eq] at h
  rw [endpt] at sy
  unfold t at h
  linarith only [h,sy,mul_lt_mul_of_pos_left lt H_pos]

private theorem closedSmall {θ : ℝ} (he : e.Fits R₃) (hf : f.Fits R₃)
    (h : -f.x*cos θ + (1/2-|f.z|)*sin θ ≤ e.x)
    (rev : π/3-deficit f.x ≤ θ) (small : θ < 2*π/3) :
    e.x = t ∧ f.x = 0 ∧ |f.z| = 1/2-q₃ ∧ θ = π/3 := by
  obtain ⟨hs,hc⟩ := closedSine (deficit_nonneg f.hx) (deficit_small _) rev small.le
  have hs' : 0.661 < sin θ := by linarith only [hs,H_bounds.1,deficit_small f.x]
  have hq : 0 < q₃ := by linarith only [q₃_bounds.1]
  have hl : H-6.4*f.x ≤ sin θ := by linarith only [hs,deficit_linear f.x]
  have hy : f.x = 0 := by
    apply le_antisymm _ f.hx
    have hx := closedDepth he
    unfold t at hx
    linarith only [hx,h,f.hx,mul_le_mul_of_nonneg_left hc f.hx,
      mul_le_mul_of_nonneg_right (closedEndpoint hf) (show 0 ≤ sin θ by linarith),
      mul_le_mul_of_nonneg_left hl hq.le,mul_le_mul_of_nonneg_left hs'.le f.hx,
      mul_le_mul_of_nonneg_left q₃_bounds.2.le f.hx]
  have ge : π/3 ≤ θ := by linarith only [rev,deficit_linear f.x,hy]
  have sin_ge : H ≤ sin θ := by linarith only [hl,hy]
  have bnd : f.x/2 + H*(1/2-|f.z|) ≤ e.x := by
    rw [hy] at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left sin_ge (closedPositive hf).le]
  obtain ⟨eq,_,endpt⟩ := closedSecondary hf he bnd
  refine ⟨eq,hy,endpt,le_antisymm ?_ ge⟩
  by_contra! bad
  have strict : H < sin θ := by
    have hp := pi_pos
    rw [← sin60]
    rcases le_total θ (π/2) with lt | gt
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) lt bad
    · rw [← sin_pi_sub θ]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [hy,endpt,eq] at h
  unfold t at h
  linarith only [h,mul_lt_mul_of_pos_left strict hq]

/-- A principal separating side has the strict angular gap unless the
owner has maximal depth and the target meets the center with a short
endpoint of length q₃. Both angular boundary cases are retained. -/
theorem closedGap (he : e.Fits R₃) (hf : f.Fits R₃)
    (h : f.Below (-cos (e.u-f.u)) (-sin (e.u-f.u)) e.x) :
    supplement e.u f.u < π/3 - deficit f.x ∨
    (e.x = t ∧ f.x = 0 ∧ |f.z| = 1/2-q₃ ∧
      (supplement e.u f.u = π/3 ∨ supplement e.u f.u = 2*π/3)) := by
  rcases lt_or_ge (supplement e.u f.u) (π/3-deficit f.x) with gap | rev
  · exact Or.inl gap
  right
  rcases lt_or_ge (supplement e.u f.u) (2*π/3) with small | big
  · obtain ⟨a,b,c,d⟩ := closedSmall he hf (by
      rw [supplement_cos,supplement_sin,← abs_neg (sin (e.u-f.u))]
      exact h.endpoints) rev small
    exact ⟨a,b,c,Or.inl d⟩
  · obtain ⟨a,b,c,d⟩ := closedBig he hf (by
      rw [supplement_cos,supplement_sin,← abs_neg (sin (e.u-f.u))]
      exact h.apex) big (supplement_range _ _).2
    exact ⟨a,b,c,Or.inr d⟩

end TrianglePacking.ThreeLower
