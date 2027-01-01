import TrianglePacking.ArcBridge
import TrianglePacking.Order

/-!
# Four exterior poses yield all eight directed arcs

The input consists of actual local vertex bounds and pairwise separating
sides. Each inward azimuth lies in the closed interval [0, 2π]. Ties
are handled by the arc bound, including a tie across the end of the interval.
-/

noncomputable section
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

/-- Convert any fitting pose below the candidate radius to the depth and
short-end convention. No angle range is needed for this conversion. -/
theorem ofPose {e : ThreeLower.Pose} {r : ℝ} (h₀ : 0 ≤ r) (small : r < R₄)
    (he : e.Fits r) : ∃ (v : Normal) (d : ℝ), Bound r v ∧ e = toPose v d := by
  have eq : R₄ = H + t := by unfold R₄ t; ring
  have le : H + e.x ≤ r := by
    by_contra! bad
    linarith only [he.2.2, sq_nonneg e.z, mul_pos (sub_pos.mpr bad)
      (show 0 < H + e.x + r by linarith [H_pos, e.hx])]
  have upper : e.x < 115 / 1000 := by linarith only [le, small, eq, t_bounds.2]
  let v : Normal := ⟨e.x, 1/2 - |e.z|, if 0 ≤ e.z then true else false, e.hx, upper⟩
  let d := e.u / π * 180
  have hd : rad d = e.u := by
    rw [show rad d = e.u / π * π by unfold d rad; ring, div_mul_cancel₀ _ pi_pos.ne']
  have hz : (toPose v d).z = e.z := by
    by_cases pos : 0 ≤ e.z
    · simp [toPose, v, pos, abs_of_nonneg pos]
    · simp [toPose, v, pos, abs_of_neg (lt_of_not_ge pos)]
  refine ⟨v, d, ⟨sub_le_self _ (abs_nonneg _), ?_⟩, ?_⟩
  · change (H+e.x)^2 + (1/2 - (1/2 - |e.z|))^2 ≤ r^2
    rw [sub_sub_cancel, sq_abs]
    exact he.2.2
  · change e = ⟨rad d, e.x, (toPose v d).z, e.hx⟩
    rw [hd, hz]

/-- Four exterior poses in a disk of radius less than R₄ are impossible
when each pair admits one of the six separating sides. -/
theorem exclude_ring {a b c d : ThreeLower.Pose} {r : ℝ}
    (h₀ : 0 ≤ r) (small : r < R₄)
    (ha : a.Fits r) (hb : b.Fits r) (hc : c.Fits r) (hd : d.Fits r)
    (ab : a.Apart b) (ac : a.Apart c) (ad : a.Apart d)
    (bc : b.Apart c) (bd : b.Apart d) (cd : c.Apart d)
    (la : 0 ≤ a.u) (ua : a.u ≤ 2*π) (lb : 0 ≤ b.u) (ub : b.u ≤ 2*π)
    (lc : 0 ≤ c.u) (uc : c.u ≤ 2*π) (ld : 0 ≤ d.u) (ud : d.u ≤ 2*π) : False := by
  have sq : r^2 < R₄^2 := by
    linarith only [mul_pos (sub_pos.mpr small) (show 0 < R₄ + r by linarith)]
  obtain ⟨p, q, s, z, pq, qs, sz, ⟨hp, lp, _⟩, ⟨hq, _, _⟩, ⟨hs, _, _⟩, ⟨hz, _, uz⟩,
    epq, eps, epz, eqs, eqz, esz⟩ :=
    orderFour ThreeLower.Pose.u ThreeLower.Pose.Apart
      (fun e => e.Fits r ∧ 0 ≤ e.u ∧ e.u ≤ 2*π) (fun h => Or.symm h)
      (a := a) (b := b) (c := c) (d := d)
      ⟨ha, la, ua⟩ ⟨hb, lb, ub⟩ ⟨hc, lc, uc⟩ ⟨hd, ld, ud⟩ ab ac ad bc bd cd
  obtain ⟨v, A, hv, rfl⟩ := ofPose h₀ small hp
  obtain ⟨w, B, hw, rfl⟩ := ofPose h₀ small hq
  obtain ⟨x, C, hx, rfl⟩ := ofPose h₀ small hs
  obtain ⟨y, D, hy, rfl⟩ := ofPose h₀ small hz
  have da : A ≤ B := rad_mono.le_iff_le.mp pq
  have db : B ≤ C := rad_mono.le_iff_le.mp qs
  have dc : C ≤ D := rad_mono.le_iff_le.mp sz
  have left : 0 ≤ A := rad_mono.le_iff_le.mp (by rw [rad_zero]; exact lp)
  have right : D ≤ 360 := rad_mono.le_iff_le.mp (by
    rw [show rad 360 = 2*π by unfold rad; ring]; exact uz)
  have fv := hv.frame sq
  have fw := hw.frame sq
  have fx := hx.frame sq
  have fy := hy.frame sq
  refine RingData.excluded ⟨v, w, x, y, B-A, C-B, D-C, A+360-D, hv, hw, hx, hy, by ring,
    arc_of_ordered fv fw da epq, arc_of_ordered fw fx db eqs, arc_of_ordered fx fy dc esz,
    ?_, ?_, ?_, ?_, ?_⟩ sq
  · exact arc_of_ordered fy fv (by linarith) (apart_add_right.mpr (apart_comm.mp epz))
  · rw [show B-A+(C-B) = C-A by ring]
    exact arc_of_ordered fv fx (da.trans db) eps
  · rw [show C-B+(D-C) = D-B by ring]
    exact arc_of_ordered fw fy (db.trans dc) eqz
  · rw [show D-C+(A+360-D) = A+360-C by ring]
    exact arc_of_ordered fx fv (by linarith) (apart_add_right.mpr (apart_comm.mp eps))
  · rw [show A+360-D+(B-A) = B+360-D by ring]
    exact arc_of_ordered fy fw (by linarith) (apart_add_right.mpr (apart_comm.mp eqz))

end TrianglePacking.FourLocal

