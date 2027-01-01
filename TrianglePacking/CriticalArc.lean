import TrianglePacking.Critical
import TrianglePacking.ArcBridge

/-! # From a closed-disk Cartesian pose to an arc up to a half-turn

The endpoint and apex projections are valid without strict containment.
The longer angular range here is used at the near-antipodal pair.
-/
noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open Real TrianglePacking.Cycle ThreeLower.Pose

variable {v w : Normal} {a b g d c k : ℝ} {s : Bool}

private theorem critical_p (h : OnDisk v) : 0 ≤ v.p := by
  have r := radius_bound
  by_contra! bad
  linarith only [h.apex,r,H_sq, v.nonneg,bad,sq_nonneg v.x,sq_nonneg v.p,
    mul_nonneg H_pos.le v.nonneg]

private theorem critical_reach (h : OnDisk v) (s : Bool) : v.p ≤ reach v s := by
  unfold reach
  split
  · linarith only [h.half]
  · exact le_rfl

theorem ofPose {e : ThreeLower.Pose}
    (he : e.Fits R₄) : ∃ (v : Normal) (d : ℝ), OnDisk v ∧ e = toPose v d := by
  have eq : R₄ = H + t := by unfold R₄ t; ring
  have le : H + e.x ≤ R₄ := by
    by_contra! bad
    linarith only [he.2.2, sq_nonneg e.z, mul_pos (sub_pos.mpr bad)
      (show 0 < H + e.x + R₄ by linarith [H_pos, e.hx, eq,t_bounds.1])]
  have upper : e.x < 115 / 1000 := by linarith only [le, eq, t_bounds.2]
  let v : Normal := ⟨e.x, 1/2 - |e.z|, if 0 ≤ e.z then true else false, e.hx, upper⟩
  let d := e.u / π * 180
  have hd : rad d = e.u := by
    rw [show rad d = e.u / π * π by unfold d rad; ring, div_mul_cancel₀ _ pi_pos.ne']
  have hz : (toPose v d).z = e.z := by
    by_cases pos : 0 ≤ e.z
    · simp [toPose, v, pos, abs_of_nonneg pos]
    · simp [toPose, v, pos, abs_of_neg (lt_of_not_ge pos)]
  refine ⟨v, d, ⟨sub_le_self _ (abs_nonneg _), ?_⟩, ?_⟩
  · change (H+e.x)^2 + (1/2 - (1/2 - |e.z|))^2 ≤ R₄^2
    rw [sub_sub_cancel, sq_abs]
    exact he.2.2
  · change e = ⟨rad d, e.x, (toPose v d).z, e.hx⟩
    rw [hd, hz]

theorem pose_short (hv : OnDisk v) (d : ℝ) : 1/2 - |(toPose v d).z| = v.p := by
  cases h : v.ccw
  · simp only [toPose, h, Bool.false_eq_true, if_false, abs_of_nonpos (sub_nonpos.mpr hv.half)]
    ring
  · simp only [toPose, h, if_true, abs_of_nonneg (sub_nonneg.mpr hv.half)]
    ring

variable {t : ℝ}

private def signed (s : Bool) (t : ℝ) : ℝ := if s then t else -t

private theorem signed_neg (s : Bool) (t : ℝ) : signed s (-t) = signed (!s) t := by
  cases s <;> simp [signed]

private theorem below (h : (toPose v d).Below c (signed s t) k) :
    -v.x*c + reach v s * t ≤ k ∧ -(H+v.x)*c + (reach v s - 1/2)*t ≤ k := by
  cases s
  · rw [← pose_minus v d]
    change -v.x*c + ((toPose v d).z - 1/2)*(-t) ≤ k ∧
      -v.x*c + ((toPose v d).z + 1/2)*(-t) ≤ k ∧
      -(H+v.x)*c + (toPose v d).z*(-t) ≤ k at h
    constructor <;> linarith only [h.1, h.2.2]
  · rw [← pose_plus v d]
    change -v.x*c + ((toPose v d).z - 1/2)*t ≤ k ∧
      -v.x*c + ((toPose v d).z + 1/2)*t ≤ k ∧
      -(H+v.x)*c + (toPose v d).z*t ≤ k at h
    constructor <;> linarith only [h.2.1, h.2.2]

private theorem principal
    (h : (toPose v d).Below (-cos (rad g)) (signed (!s) (sin (rad g))) w.x) :
    Principal s v w g := by
  obtain ⟨endpoint, apex⟩ := below h
  constructor <;> linarith only [endpoint, apex]

private theorem floor (hv : OnDisk v) (hc : c ≤ 1) (h : (toPose v d).Below c t k) :
    -v.x ≤ k := by
  have he := h.endpoints
  rw [Rigid.pose_short hv] at he
  change -v.x*c + v.p*|t| ≤ k at he
  have hp : 0 ≤ v.p := by linarith only [critical_p hv]
  linarith only [he, mul_nonneg hp (abs_nonneg t), mul_le_mul_of_nonneg_left hc v.nonneg]

/-- The opposite of the relevant secondary normal is 60° along the
given turn. The other endpoint is tested after crossing that direction. -/
private theorem correct_side (hw : OnDisk w)
    (h : (toPose w d).Below (cos (rad (60-g))) (signed s (sin (rad (60-g))))
      (-(v.x/2 + H * reach v (!s)))) : Alternative s v w g := by
  by_cases eq : v.ccw = s
  · have len : reach v (!s) = v.p := by cases s <;> simp [reach, eq]
    rw [len] at h
    apply Or.inr
    apply Or.inl
    refine ⟨eq, ?_⟩
    rcases le_or_gt g 60 with low | high
    · rw [if_pos low, abs_of_nonneg (sub_nonneg.mpr low)]
      linarith only [(below h).1]
    · rw [if_neg (not_le.mpr high), abs_of_nonpos (sub_nonpos.mpr high.le),
        show rad (-(60-g)) = -rad (60-g) by unfold rad; ring, sin_neg, cos_neg]
      have flip : signed s (sin (rad (60-g))) = signed (!s) (-sin (rad (60-g))) := by
        rw [← signed_neg, neg_neg]
      rw [flip] at h
      linarith only [(below h).1]
  · have len : reach v (!s) = 1 - v.p := by
      cases e : v.ccw <;> cases s <;> simp_all [reach]
    rw [len] at h
    exact Or.inr (Or.inr (Or.inr (by linarith only [floor hw (cos_le_one _) h])))

/-- For the other secondary normal use the minimum of the two reaches.
This is valid even when the offset g + 60° crosses 180°. -/
private theorem opposite_side (hv : OnDisk v) (hw : OnDisk w)
    (h : (toPose w d).Below (cos (rad (g+60))) (signed (!s) (sin (rad (g+60))))
      (-(v.x/2 + H * reach v s))) : Alternative s v w g := by
  have lower := h.endpoints
  rw [Rigid.pose_short hw] at lower
  have ab : |signed (!s) (sin (rad (g+60)))| = |sin (rad (g+60))| := by
    cases s <;> simp [signed]
  rw [ab] at lower
  change -w.x * cos (rad (g+60)) + w.p * |sin (rad (g+60))| ≤
    -(v.x/2 + H * reach v s) at lower
  exact Or.inr (Or.inr (Or.inl (by
    linarith only [lower, mul_le_mul_of_nonneg_left (critical_reach hv s) H_pos.le])))



private theorem pose_u (v : Normal) (d : ℝ) : (toPose v d).u = rad d := rfl
private theorem pose_x (v : Normal) (d : ℝ) : (toPose v d).x = v.x := rfl

/-- Each of the six separating sides gives one of the projected alternatives
on the directed arc. No lower bound on the gap is assumed. -/
theorem arc_of_apart (hv : OnDisk v) (hw : OnDisk w) (lg : 0 ≤ g)
    (h : (toPose v a).Apart (toPose w (a + g))) : FullArc v w g := by
  refine ⟨lg, fun _ => ?_⟩
  simp only [Apart, Cuts, pose_u, pose_x, pose_plus, pose_minus] at h
  rcases h with (h | h | h) | (h | h | h)
  · rw [show rad a - rad (a + g) = -rad g by unfold rad; ring, cos_neg, sin_neg, neg_neg] at h
    exact Or.inr (Or.inl (principal (s := false) h))
  · rw [show rad a + 2*π/3 - rad (a + g) = π - rad (g+60) by unfold rad; ring,
      cos_pi_sub, sin_pi_sub, neg_neg] at h
    exact Or.inl (opposite_side (s := true) hv hw h)
  · rw [show rad a - 2*π/3 - rad (a + g) = rad (60-g) - π by unfold rad; ring,
      cos_sub_pi, sin_sub_pi, neg_neg, neg_neg] at h
    exact Or.inl (correct_side (s := true) hw h)
  · rw [show rad (a + g) - rad a = rad g by unfold rad; ring] at h
    exact Or.inl (Or.inl (principal (s := true) h))
  · rw [show rad (a + g) + 2*π/3 - rad a = π - rad (60-g) by unfold rad; ring,
      cos_pi_sub, sin_pi_sub, neg_neg] at h
    exact Or.inr (correct_side (s := false) hv h)
  · rw [show rad (a + g) - 2*π/3 - rad a = rad (g+60) - π by unfold rad; ring,
      cos_sub_pi, sin_sub_pi, neg_neg, neg_neg] at h
    exact Or.inr (opposite_side (s := false) hw hv h)

/-- A version with the two angles given separately. -/
theorem arc_of_ordered (hv : OnDisk v) (hw : OnDisk w) (le : a ≤ b)
    (h : (toPose v a).Apart (toPose w b)) : FullArc v w (b - a) := by
  apply arc_of_apart (a := a) hv hw (sub_nonneg.mpr le)
  rwa [add_sub_cancel]

end TrianglePacking.FourLocal.Rigid
