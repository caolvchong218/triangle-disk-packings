import TrianglePacking.RigidityBridge
import TrianglePacking.RigiditySpan

/-! # The third triangle cannot move
Both possible separating sides give upper bounds on the deviation,
and the other ordinary pair gives an incompatible lower bound. -/
noncomputable section
namespace TrianglePacking.ThreeLower.Rigidity
open Real
variable {a b c : Pose} {s : ℝ}

private theorem short_end (hb : b.Fits R₃) (p : Primary c b) (xc : c.x = 0)
    (hi : supplement b.u c.u ≤ π/3) (lo : deficit b.x ≤ supplement b.u c.u) :
    supplement b.u c.u = 0 := by
  let w := supplement b.u c.u
  have hw : 0 ≤ w := (supplement_range _ _).1
  have hπ : w < π/2 := by unfold w; linarith [pi_pos]
  have hp := closedPositive hb
  have cospos : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hπ⟩
  have trig := le_tan hw hπ
  rw [tan_eq_sin_div_cos,le_div_iff₀ cospos] at trig
  have proj : -b.x*cos w + (1/2-|b.z|)*sin w ≤ 0 := by
    unfold w
    rw [supplement_cos,supplement_sin,cos_swap b.u,sin_swap b.u,← xc]
    exact Pose.Below.endpoints p
  have turn : w * (1/2-|b.z|) ≤ b.x := by
    apply le_of_mul_le_mul_right _ cospos
    linarith only [proj,mul_le_mul_of_nonneg_right trig hp.le]
  change deficit b.x ≤ w at lo
  change w = 0
  by_contra! ne
  have pos := lt_of_le_of_ne hw (Ne.symm ne)
  have bound : w < 0.32 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [turn,closedSlope hb,hp]
  have high : w < 10*b.x := by
    have q : 0.1 < 1/2-|b.z| := by linarith only [closedEndpoint hb,b.hx,q₃_bounds.1]
    linarith only [turn, mul_lt_mul_of_pos_left q pos]
  exact (lt_min high bound).not_ge lo

private theorem long_end (hb : b.Fits R₃) (p : Primary b c) (xc : c.x = 0)
    (hi : supplement b.u c.u ≤ π/3) (lo : deficit b.x ≤ supplement b.u c.u)
    (hs : s = 1 ∨ s = -1) (zc : c.z = s*(q₃-1/2))
    (si : sin (b.u-c.u) = s*sin (supplement b.u c.u)) :
    supplement b.u c.u = 0 := by
  let w := supplement b.u c.u
  have hw : 0 ≤ w := (supplement_range _ _).1
  have hπ : w ≤ π/2 := by unfold w; linarith [pi_pos]
  have hsin : 0.6*w ≤ sin w := by
    have half : (0.6:ℝ) ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d4])
    exact (mul_le_mul_of_nonneg_right half hw).trans (mul_le_sin hw hπ)
  have proj : (1-q₃)*sin w ≤ b.x := by
    unfold Primary Pose.Below at p
    rw [xc,zc,si] at p
    unfold w
    rcases hs with rfl | rfl
    · linarith only [p.1]
    · linarith only [p.2.1]
  have hq : 0.89 < 1-q₃ := by linarith only [q₃_bounds.2]
  have turn : w ≤ 2*b.x := by
    linarith only [proj,hw,mul_le_mul_of_nonneg_left hsin (by linarith only [hq] : 0 ≤ 1-q₃),
      mul_le_mul_of_nonneg_right hq.le hw]
  change deficit b.x ≤ w at lo
  change w = 0
  by_contra! ne
  have pos := lt_of_le_of_ne hw (Ne.symm ne)
  exact (lt_min (show w < 10*b.x by linarith only [turn,pos])
    (show w < 0.32 by linarith only [turn,closedDepth hb,t_bounds.2])).not_ge lo

/-- With C at a signed 60° from A the remaining triangle is antipodal
to C. Its short endpoint agrees with the short endpoint of C. -/
theorem third_fixed (ha : a.Fits R₃) (hb : b.Fits R₃)
    (ac : Limit a c (1/2)) (ab : Choice a b) (bc : Choice b c) :
    a.z = 0 ∧ b.x = 0 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      sin (c.u-a.u) = s*H ∧ c.z = s*(q₃-1/2) ∧
      cos (b.u-a.u) = -(1/2) ∧ sin (b.u-a.u) = -(s*H) ∧ b.z = s*(1/2-q₃) := by
  have za : a.z = 0 := by
    have h := ha.2.2
    rw [ac.deep,R₃_eq,show H * (1+q₃) = H+t by unfold t; ring] at h
    nlinarith only [h]
  obtain ⟨s,hs,sc,zc⟩ := ac.turn
  obtain ⟨reg,reg'⟩ := other_pairs ac ab bc
  obtain ⟨hi,si,span⟩ := arc_span ac reg reg' hs sc
  have lo := deviation_lower ac reg (closedDepth hb) span
  have hw : supplement b.u c.u = 0 := by
    rcases reg' with p | p
    · exact long_end hb p.1 ac.zero hi lo hs zc si
    · exact short_end hb p.1 ac.zero hi lo
  obtain ⟨xb,rest⟩ := last_offset ac reg hs sc si hw
  exact ⟨za,xb,s,hs,sc,zc,rest⟩

end TrianglePacking.ThreeLower.Rigidity
