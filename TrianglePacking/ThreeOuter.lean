import TrianglePacking.Angles

/-! An angular obstruction in an open disk of the conjectured radius.
Coordinates in the frame (outward normal, tangent) are (-x,z±1/2) and
(-H-x,z), with p=1/2-|z|. Angles in this module are measured in radians.
The estimates use the open disk because we are proving a lower bound. -/
noncomputable section
namespace TrianglePacking.ThreeLower
open Real

def t := H * q₃

theorem t_bounds : 0.08748 < t ∧ t < 0.08750 := by
  obtain ⟨h,k⟩ := H_bounds
  obtain ⟨a,b⟩ := q₃_bounds
  unfold t
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr a), h, a]
  · nlinarith only [mul_pos (sub_pos.mpr k) (show 0 < q₃ by linarith),
      mul_pos (sub_pos.mpr b) (show (0:ℝ) < 0.86603 by norm_num)]

theorem radius_sq : R₃^2 = H^2 + (1/2-q₃)^2 := by
  rw [R₃_eq, mul_pow, H_sq]
  linear_combination -q₃_eq / 4

theorem radius_pos : 0 < R₃ := by
  rw [R₃_eq]
  exact mul_pos H_pos (by linarith [q₃_bounds.1])

/-- A single exterior triangle. Only the opposite vertex's disk constraint
is needed. The longer and shorter ends of the base may be exchanged. -/
structure Outer where
  x : ℝ
  p : ℝ
  nonneg : 0 ≤ x
  short : p ≤ 1/2
  vertex : (H+x)^2 + (1/2-p)^2 < R₃^2

theorem Outer.depth (e : Outer) : e.x < t := by
  have h := e.vertex
  rw [R₃_eq] at h
  have hm : H * (1+q₃) = H + t := by unfold t; ring
  rw [hm] at h
  by_contra! rev
  nlinarith only [h, sq_nonneg (1/2-e.p),
    mul_nonneg (sub_nonneg.mpr rev) (show 0 ≤ e.x+t+2*H by
      linarith [H_pos,t_bounds.1,e.nonneg])]

/-- The tangent bound also applies to a small negative depth, used for
the interior triangle. -/
theorem tangent {x p : ℝ} (h : (H+x)^2 + (1/2-p)^2 < R₃^2) :
    H*x < (1/2-q₃)*(p-q₃) := by
  rw [radius_sq] at h
  nlinarith only [h, sq_nonneg x, sq_nonneg (p-q₃)]

theorem Outer.endpoint (e : Outer) : q₃ + 13/6 * e.x < e.p := by
  have hs : (1/2-q₃)*(13/6) ≤ H := by linarith [H_bounds.1,q₃_bounds.1]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1/2-q₃ by linarith [q₃_bounds.2])
  nlinarith only [tangent e.vertex, mul_le_mul_of_nonneg_right hs e.nonneg]

theorem Outer.pos (e : Outer) : 0 < e.p := by
  linarith [e.endpoint,q₃_bounds.1,e.nonneg]

theorem Outer.slope (e : Outer) : 9/2 * e.x < e.p := by
  have hr : R₃ < 0.95353 := by
    rw [R₃_eq, mul_add, mul_one]
    change H + t < _
    linarith [H_bounds.2,t_bounds.2]
  let z := (9/2)*(H+e.x) + (1/2-e.p)
  have hz : z^2 < 85/4 * R₃^2 := by
    unfold z
    nlinarith only [e.vertex, sq_nonneg ((H+e.x) - 9/2*(1/2-e.p))]
  by_contra! rev
  have hl : 4.39709 ≤ z := by unfold z; linarith [H_bounds.1]
  nlinarith only [hz, mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ z + 4.39709 by linarith),
    mul_pos (sub_pos.mpr hr) (show 0 < 0.95353 + R₃ by linarith [radius_pos])]

theorem Outer.secondary (e : Outer) : t < e.x/2 + H*e.p := by
  unfold t
  have hp : q₃ < e.p := by linarith [e.nonneg,e.endpoint]
  linarith only [e.nonneg, mul_lt_mul_of_pos_left hp H_pos]

def deficit (y : ℝ) := min (10*y) 0.32

theorem deficit_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ deficit y :=
  le_min (by linarith) (by norm_num)

theorem deficit_small (y : ℝ) : deficit y ≤ 0.32 := min_le_right _ _

theorem deficit_linear (y : ℝ) : deficit y ≤ 10*y := min_le_left _ _

private theorem trig {d : ℝ} (hd : 0 ≤ d) (hb : d ≤ 0.32) :
    H - 0.64*d ≤ sin (π/3-d) ∧ cos (π/3-d) ≤ 0.78 := by
  rw [sin_sub, cos_sub, sin60, cos_pi_div_three]
  constructor
  · have hv : 1 - 0.16*d ≤ cos d := by
      nlinarith only [one_sub_sq_div_two_le_cos (x := d),
        mul_nonneg hd (sub_nonneg.mpr hb)]
    nlinarith only [mul_le_mul_of_nonneg_left hv H_pos.le, Real.sin_le hd,
      mul_nonneg hd (show 0 ≤ 0.875 - H by linarith [H_bounds.2])]
  · have hh : sin d ≤ 0.32 := (Real.sin_le hd).trans hb
    nlinarith only [cos_le_one d,mul_le_mul_of_nonneg_left hh H_pos.le,H_bounds.2]

private theorem sin_lower {θ d : ℝ} (hd : 0 ≤ d) (hb : d ≤ 0.32)
    (ha : π/3-d ≤ θ) (hc : θ ≤ 2*π/3) :
    H - 0.64*d ≤ sin θ ∧ cos θ ≤ 0.78 := by
  obtain ⟨s,c⟩ := trig hd hb
  have hp := Real.pi_gt_three
  constructor
  · by_cases h : θ ≤ π/2
    · exact s.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) h ha)
    · rw [← sin_pi_sub θ]
      exact s.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith))
  · exact (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) ha).trans c

/-- A principal test of e by an owner of depth x. θ is the angle from e's
normal to the negative of the owner's normal. The two inequalities are
respectively an endpoint and the opposite vertex projections. -/
structure Principal (x : ℝ) (e : Outer) (θ : ℝ) : Prop where
  low : 0 ≤ θ
  high : θ ≤ π
  base : -e.x*cos θ + e.p*sin θ ≤ x
  apex : -(H+e.x)*cos θ - (1/2-e.p)*sin θ ≤ x

theorem Principal.gap {x θ : ℝ} {e : Outer} (h : Principal x e θ) (hx : x ≤ t) :
    θ < π/3 - deficit e.x := by
  by_contra! rev
  by_cases big : 2*π/3 ≤ θ
  · have hc : cos θ ≤ -(1/2) := by
      have k := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ 2*π/3) h.high big
      rw [show 2*π/3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three] at k
      exact k
    have hs : sin θ ≤ H := by
      rw [← sin_pi_sub θ, ← sin60]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.high,pi_pos])
        (by linarith [pi_pos]) (by linarith)
    nlinarith only [h.apex, hx, e.secondary,
      mul_le_mul_of_nonneg_left hc (show 0 ≤ H+e.x by linarith [H_pos,e.nonneg]),
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr e.short)]
  · obtain ⟨hs,hc⟩ := sin_lower (deficit_nonneg e.nonneg) (deficit_small _) rev
      (by linarith)
    have hs' : 0.661 < sin θ := by linarith [H_bounds.1,deficit_small e.x]
    have hq : 0 < q₃ := by linarith [q₃_bounds.1]
    have hq' : H - 6.4*e.x ≤ sin θ := by linarith [deficit_linear e.x]
    unfold t at hx
    nlinarith only [hx, h.base, e.nonneg,
      mul_le_mul_of_nonneg_left hc e.nonneg,
      mul_lt_mul_of_pos_right e.endpoint (show 0 < sin θ by linarith),
      mul_le_mul_of_nonneg_left hq' hq.le,
      mul_le_mul_of_nonneg_left hs'.le e.nonneg,
      mul_le_mul_of_nonneg_left q₃_bounds.2.le e.nonneg]

/-- The two ways a separating side can occur. A secondary side has support
at least x/2 + H p, and the other triangle's support is at least minus its
depth because the perpendicular foot is on its base. -/
def SideTest (a b : Outer) (θ : ℝ) : Prop :=
  Principal a.x b θ ∨ a.x/2 + H*a.p ≤ b.x

theorem SideTest.gap {a b : Outer} {θ : ℝ} (h : SideTest a b θ) :
    θ < π/3 - deficit b.x := by
  rcases h with hp | hs
  · exact hp.gap a.depth.le
  · linarith [a.secondary,b.depth]

/-- θ is the supplement of the smaller angle between principal normals. -/
def Pair (a b : Outer) (θ : ℝ) : Prop := SideTest a b θ ∨ SideTest b a θ

theorem Pair.short {a b : Outer} {θ : ℝ} (h : Pair a b θ) : θ < π/3 := by
  rcases h with hp | hp
  · linarith [hp.gap,deficit_nonneg b.nonneg]
  · linarith [hp.gap,deficit_nonneg a.nonneg]

/-- No assumption of cyclic order: a negative squared norm of the sum of
three unit normals would result. The dot products are -cos θ. -/
theorem noThreeExterior (a b c : Outer) (u v w : Point)
    (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (α β γ : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (huv : dot u v = -cos α) (hvw : dot v w = -cos β) (hwu : dot w u = -cos γ)
    (ab : Pair a b α) (bc : Pair b c β) (ca : Pair c a γ) : False := by
  have aux : ∀ z : ℝ, 0 ≤ z → z < π/3 → 1/2 < cos z := by
    intro z hz h
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi hz (by linarith [pi_pos]) h
  have x := aux _ ha ab.short
  have y := aux _ hb bc.short
  have z := aux _ hc ca.short
  unfold dot at *
  nlinarith only [x,y,z,hu,hv,hw,huv,hvw,hwu,
    sq_nonneg (u.1+v.1+w.1),sq_nonneg (u.2+v.2+w.2)]

end TrianglePacking.ThreeLower
