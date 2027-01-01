import TrianglePacking.FourPairs

/-!
# Sharpness of the exterior ring constraints

Use the cyclic order A, C, D, B from the Cartesian construction. This
checks feasibility in the relaxed normal-coordinate model. The independent
Cartesian packing theorem is in TrianglePacking.UpperFour.
-/

noncomputable section
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

private def nA : Normal :=
  ⟨t, 1 / 2, true, by linarith only [t_bounds.1], by linarith only [t_bounds.2]⟩

private def nC : Normal := ⟨0, q, false, le_rfl, by norm_num⟩
private def nD : Normal := ⟨0, q, true, le_rfl, by norm_num⟩

private def nB : Normal :=
  ⟨u, pStar, true, by linarith only [u_bounds.1], by linarith only [u_bounds.2]⟩

/-- At 60 degrees the two projections coincide, and at 120 degrees
neither can increase. -/
private theorem projections {s : Bool} {v w : Normal}
    (h : v.x / 2 + H * reach v (!s) ≤ w.x) :
    Principal s v w 60 ∧ Principal s v w 120 := by
  constructor
  · constructor <;> rw [rad_sixty, cos_pi_div_three, sin60] <;> linarith only [h]
  · have hrad : rad 120 = π - π / 3 := by unfold rad; ring
    constructor <;> rw [hrad, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin60] <;>
      linarith only [h, v.nonneg, H_pos]

/-- A, C, D, B have depths t, 0, 0, u, respectively. The flags of C
and D are opposite because their principal normals are antipodal. -/
theorem achieved : Nonempty (RingData R₄) := by
  have hut : u ≤ t := by linarith only [u_bounds.2, t_bounds.1]
  have ca := projections (s := false) (v := nC) (w := nA) (by
    change 0 / 2 + u ≤ t
    linarith only [hut])
  have db := projections (s := true) (v := nD) (w := nB) (by
    change 0 / 2 + u ≤ u
    linarith)
  have ba := projections (s := true) (v := nB) (w := nA) (by
    change u / 2 + H * pStar ≤ t
    exact t_eq.ge)
  have da := projections (s := true) (v := nD) (w := nA) (by
    change 0 / 2 + u ≤ t
    linarith only [hut])
  have cb := projections (s := false) (v := nC) (w := nB) (by
    change 0 / 2 + u ≤ u
    linarith)
  have hA : Bound R₄ nA := by
    refine ⟨le_rfl, ?_⟩
    have hr : R₄ = H + t := by unfold R₄ t; ring
    simp [nA, hr]
  have hC : Bound R₄ nC := by
    exact ⟨by change q ≤ 1 / 2; linarith only [q_bounds.2],
      by simpa [nC] using radius0.ge⟩
  have hD : Bound R₄ nD := ⟨hC.half, hC.apex⟩
  have hB : Bound R₄ nB := by
    exact ⟨by change pStar ≤ 1 / 2; linarith only [pStar_bounds.2], radiusU.ge⟩
  have hsum : (60 : ℝ) + 60 = 120 := by norm_num
  exact ⟨{
    a := nA, b := nC, c := nD, d := nB
    α := 60, β := 180, γ := 60, δ := 60
    ha := hA, hb := hC, hc := hD, hd := hB
    total := by norm_num
    ab := ⟨by norm_num, fun _ => Or.inr (Or.inl ca.1)⟩
    bc := by norm_num [Arc]
    cd := ⟨by norm_num, fun _ => Or.inl (Or.inl db.1)⟩
    da := ⟨by norm_num, fun _ => Or.inl (Or.inl ba.1)⟩
    ac := by norm_num [Arc]
    bd := by norm_num [Arc]
    ca := by rw [hsum]; exact ⟨by norm_num, fun _ => Or.inl (Or.inl da.2)⟩
    db := by rw [hsum]; exact ⟨by norm_num, fun _ => Or.inr (Or.inl cb.2)⟩
  }⟩

/-- The relaxed exterior constraints have exactly this minimum over
nonnegative radii. -/
theorem sharpRing : IsLeast {r : ℝ | 0 ≤ r ∧ Nonempty (RingData r)} R₄ := by
  have hR : 0 < R₄ := mul_pos H_pos (by linarith only [w_bounds.1])
  refine ⟨⟨hR.le, achieved⟩, ?_⟩
  rintro r ⟨hr, ⟨data⟩⟩
  apply le_of_not_gt
  intro h
  exact data.excluded (by
    linarith only [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hR hr)])

end TrianglePacking.FourLocal
