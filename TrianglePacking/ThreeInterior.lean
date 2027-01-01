import TrianglePacking.ThreeOuter

/-! Interior triangle analysis. The parameters a,b,c are the support numbers,
with c largest. Separators point from the interior triangle to the other two.
We use the interval [-120°,240°] for their arguments relative to the first
side normal. The boundary of this interval is the third side normal. -/
noncomputable section
namespace TrianglePacking.ThreeLower
open Real

/-- Vertex opposite the side of support b, in the frame of that side. -/
def Corner (a b : ℝ) : Prop :=
  (H-b)^2 + (1/2 - (a+b/2)/H)^2 < R₃^2

theorem Corner.affine {a b : ℝ} (h : Corner a b) (hb : 0 ≤ b) :
    t ≤ a + 5/2*b := by
  unfold Corner at h
  rw [sub_eq_add_neg H b] at h
  have u := mul_lt_mul_of_pos_right (tangent h) H_pos
  have hv : (1/2-q₃)*((a+b/2)/H-q₃)*H = (1/2-q₃)*(a+b/2-t) := by
    unfold t
    rw [mul_assoc,sub_mul ((a+b/2)/H) q₃ H,div_mul_cancel₀ _ H_pos.ne',mul_comm q₃ H]
  rw [hv, show H * -b * H = -(H^2)*b by ring, H_sq] at u
  apply le_of_mul_le_mul_left _ (show 0 < 1/2-q₃ by linarith [q₃_bounds.2])
  nlinarith only [u, mul_nonneg hb (show 0 ≤ 2*(1/2-q₃) - 3/4 by linarith [q₃_bounds.2])]

structure Inner where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  ac : a ≤ c
  bc : b ≤ c
  total : a+b+c = H
  ca : Corner a b
  cb : Corner b a

/-- The test has support r at angle z. In each normal sector the vertex
common to its bounding sides has the indicated projection. -/
structure Sector (a b c z r : ℝ) : Prop where
  lo : -(2*π/3) ≤ z
  hi : z ≤ 4*π/3
  left : z ≤ 0 → a*sin (2*π/3+z) + c*sin (-z) ≤ H*r
  middle : 0 ≤ z → z ≤ 2*π/3 → a*sin (2*π/3-z) + b*sin z ≤ H*r
  right : 2*π/3 ≤ z → b*sin (4*π/3-z) + c*sin (z-2*π/3) ≤ H*r

theorem Sector.reverse {a b c z r : ℝ} (h : Sector a b c z r) :
    Sector b a c (2*π/3-z) r := by
  refine ⟨by linarith [h.hi], by linarith [h.lo], ?_, ?_, ?_⟩
  · intro hz
    rw [show 2*π/3+(2*π/3-z)=4*π/3-z by ring, show -(2*π/3-z)=z-2*π/3 by ring]
    exact h.right (by linarith)
  · intro hl hh
    rw [show 2*π/3-(2*π/3-z)=z by ring, add_comm]
    exact h.middle (by linarith) (by linarith)
  · intro hz
    rw [show 4*π/3-(2*π/3-z)=2*π/3+z by ring, show (2*π/3-z)-2*π/3= -z by ring]
    exact h.left (by linarith)

private theorem centralSine {u : ℝ} (lo : π/3 ≤ u) (hi : u ≤ 2*π/3) :
    H ≤ sin u := by
  rw [← sin60]
  by_cases h : u ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h lo
  · rw [← sin_pi_sub u]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith) (by linarith)

theorem Sector.escape {a b c z r : ℝ} (h : Sector a b c z r)
    (ha : 0 < a) (hc : H ≤ 3*c) (hr : r ≤ t) : -0.3 < z := by
  by_contra! hx
  have hp := pi_gt_three
  have hs : 0.29 < sin (-z) := by
    have aux : (0.29:ℝ) < sin 0.3 := by
      linarith [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.3)]
    by_cases sm : -z ≤ π/2
    · exact aux.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith) sm (by linarith))
    · exact lt_of_lt_of_le (by linarith [H_bounds.1] : 0.29 < H)
        (centralSine (by linarith) (by linarith [h.lo]))
  have h0 := sin_nonneg_of_nonneg_of_le_pi (by linarith [h.lo] : 0 ≤ 2*π/3+z) (by linarith)
  nlinarith only [h.left (by linarith), mul_nonneg ha.le h0, hc, H_pos,
    mul_lt_mul_of_pos_left hs (show 0 < c by linarith [H_pos]),
    mul_le_mul_of_nonneg_left (hr.trans t_bounds.2.le) H_pos.le]

/-- Near the first normal the first coefficient is at least one. -/
theorem Sector.near {a b c z r : ℝ} (h : Sector a b c z r) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hl : -0.3 < z) (hu : z ≤ π/3) : a ≤ r := by
  have hp := pi_gt_three
  apply le_of_mul_le_mul_left _ H_pos
  rcases le_total z 0 with neg | pos
  · have hs : H ≤ sin (2*π/3+z) := centralSine (by linarith) (by linarith)
    have ht := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -z) (by linarith)
    nlinarith only [h.left neg, mul_le_mul_of_nonneg_left hs ha.le, mul_nonneg hc.le ht]
  · have hs : H ≤ sin (2*π/3-z) := centralSine (by linarith) (by linarith)
    have ht := sin_nonneg_of_nonneg_of_le_pi pos (by linarith)
    nlinarith only [h.middle pos (by linarith),mul_le_mul_of_nonneg_left hs ha.le,
      mul_nonneg hb.le ht]

theorem Sector.drift {a b c z r : ℝ} (h : Sector a b c z r) (ha : 0 < a)
    (hc : H-2*t ≤ c) (hl : -0.3 < z) (har : a ≤ r) : -z ≤ 2*(r-a) := by
  rcases le_total 0 z with pos | neg
  · linarith
  have hp := pi_gt_three
  have hs : H ≤ sin (2*π/3+z) := centralSine (by linarith) (by linarith)
  have ht : 0.98*(-z) ≤ sin (-z) := by
    have hh := mul_nonneg (show 0 ≤ -z by linarith) (show 0 ≤ 0.3^2-(-z)^2 by
      nlinarith [mul_nonneg (show 0 ≤ 0.3+z by linarith) (show 0 ≤ 0.3-z by linarith)])
    nlinarith only [hh,neg,sin_ge_sub_cube (show 0 ≤ -z by linarith)]
  apply le_of_mul_le_mul_left _ H_pos
  nlinarith only [h.left neg, mul_le_mul_of_nonneg_left hs ha.le,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ c by linarith [H_bounds.1,t_bounds.2]),
    mul_nonneg (show 0 ≤ -z by linarith)
      (show 0 ≤ 0.98*c - H/2 by linarith [H_bounds.1,t_bounds.2])]

/-- The test direction's angle to the reflected exterior normal is α. -/
structure Contact (e : Outer) (r α : ℝ) : Prop where
  pos : 0 < r
  lo : 0 ≤ α
  hi : α ≤ π
  test : r + e.p*sin α ≤ e.x*cos α

theorem Contact.turn {e : Outer} {r α : ℝ} (h : Contact e r α) :
    α * e.p ≤ e.x-r := by
  have hc : α < π/2 := by
    by_contra! ge
    have hc := cos_nonpos_of_pi_div_two_le_of_le ge (by linarith [h.hi,pi_pos])
    linarith only [h.pos,h.test,mul_nonpos_of_nonneg_of_nonpos e.nonneg hc,
      mul_nonneg e.pos.le (sin_nonneg_of_nonneg_of_le_pi h.lo h.hi)]
  have hp := cos_pos_of_mem_Ioo (show α ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [h.lo,pi_pos],hc⟩)
  have hu := Real.le_tan h.lo hc
  rw [tan_eq_sin_div_cos, le_div_iff₀ hp] at hu
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [h.test, mul_le_mul_of_nonneg_left hu e.pos.le,
    mul_le_mul_of_nonneg_left (cos_le_one α) h.pos.le]

theorem Contact.support {e : Outer} {r α : ℝ} (h : Contact e r α) : r ≤ e.x := by
  linarith only [h.turn,mul_nonneg h.lo e.pos.le]

theorem Contact.cap {e : Outer} {r α : ℝ} (h : Contact e r α) : α ≤ 2/9 := by
  apply le_of_mul_le_mul_right _ e.pos
  linarith only [h.turn,e.slope,h.pos]

end TrianglePacking.ThreeLower
