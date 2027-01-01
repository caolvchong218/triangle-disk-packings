import TrianglePacking.CentralCut
import TrianglePacking.ArcBridge
import TrianglePacking.FourFlank

/-!
# Projecting a central separation onto the two ends of the sector

For each exterior normal, either a central side separates or the exterior
principal side tests a central vertex. Near an end of the sector only the
adjacent central side can separate. The sign of the deviation then picks
the endpoint of the exterior base.
-/

noncomputable section
namespace TrianglePacking.FourLocal
open Real ThreeLower TrianglePacking.Cycle

variable {i : Core} {v : Normal} {d e z A B C : ℝ} {turn : Bool}

private theorem base_bound (hv : Frame v)
    (h : (toPose v d).Below (cos z) (sin z) (-A)) : A ≤ v.x * cos z := by
  have he := h.endpoints
  rw [pose_short hv] at he
  change -v.x * cos z + v.p * |sin z| ≤ -A at he
  have hp : 0 ≤ v.p := by linarith only [hv.linear, q_bounds.1, v.nonneg]
  linarith only [he, mul_nonneg hp (abs_nonneg (sin z))]

private theorem support_bound (hv : Frame v)
    (h : (toPose v d).Below (cos z) (sin z) (-A)) : A ≤ v.x := by
  exact (base_bound hv h).trans (by simpa using mul_le_mul_of_nonneg_left (cos_le_one z) v.nonneg)

private theorem sine_large (lo : π / 3 ≤ z) (hi : z ≤ 2 * π / 3) : H ≤ sin z := by
  rw [← sin60]
  rcases le_total z (π / 2) with small | large
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) small lo
  · rw [← sin_pi_sub z]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith) (by linarith)

private theorem sector_piece {x y k : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : x + y = 2 * π / 3)
    (h : A * sin x + B * sin y ≤ H * k) : A ≤ k ∨ B ≤ k := by
  rcases le_total (π / 3) x with big | small
  · left
    apply le_of_mul_le_mul_left _ H_pos
    linarith only [h, mul_le_mul_of_nonneg_left (sine_large big (by linarith)) ha.le,
      mul_nonneg hb.le (sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_pos]))]
  · right
    apply le_of_mul_le_mul_left _ H_pos
    linarith only [h, mul_le_mul_of_nonneg_left (sine_large (z := y)
      (by linarith) (by linarith)) hb.le,
      mul_nonneg ha.le (sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos]))]

private theorem small_side (hv : Frame v) (h : CentralCut i (toPose v d)) :
    i.a ≤ v.x ∨ i.b ≤ v.x := by
  rcases h with ha | hb | hc | hs
  · exact Or.inl (support_bound hv ha)
  · exact Or.inr (support_bound hv hb)
  · exact Or.inl (i.ac.trans (support_bound hv hc))
  change Sector i.a i.b i.c (rad d) v.x at hs
  have pc := i.ha.trans_le i.ac
  rcases le_total (rad d) 0 with left | pos
  · have ht := sector_piece i.ha pc (by linarith [hs.lo]) (by linarith) (by ring) (hs.left left)
    exact Or.inl (ht.elim id (i.ac.trans ·))
  rcases le_total (rad d) (2 * π / 3) with middle | right
  · exact sector_piece i.ha i.hb (by linarith) pos (by ring) (hs.middle pos middle)
  · have ht := sector_piece i.hb pc (by linarith [hs.hi]) (by linarith) (by ring) (hs.right right)
    exact Or.inr (ht.elim id (i.bc.trans ·))

theorem CentralCut.depth_support (h : CentralCut i (toPose v d)) (hv : Frame v) :
    0 < v.x ∧ 0.375 < i.c := by
  rcases small_side hv h with ha | hb
  · exact ⟨i.ha.trans_le ha, by linarith only [i.total, i.bc, ha, v.upper, H_bounds.1]⟩
  · exact ⟨i.hb.trans_le hb, by linarith only [i.total, i.ac, hb, v.upper, H_bounds.1]⟩

private def sideTest (turn : Bool) (v : Normal) (d e A : ℝ) : Prop :=
  (toPose v d).Below (cos (rad e)) (if turn then sin (rad e) else -sin (rad e)) (-A)

private theorem sideTest.test (h : sideTest turn v d e A) (B : ℝ) :
    FlankTest turn v e A B := by
  left
  cases turn
  · rw [← pose_minus v d]
    have he : -v.x * cos (rad e) + ((toPose v d).z - 1 / 2) * (-sin (rad e)) ≤ -A := h.1
    linarith only [he]
  · rw [← pose_plus v d]
    have he : -v.x * cos (rad e) + ((toPose v d).z + 1 / 2) * sin (rad e) ≤ -A := h.2.1
    linarith only [he]

private theorem neg_rad (e : ℝ) : rad (-e) = -rad e := by unfold rad; ring

private theorem sideTest.flip (h : sideTest turn v d e A) : sideTest (!turn) v d (-e) A := by
  cases turn <;> simp [sideTest, neg_rad] at h ⊢ <;> exact h

private theorem make_flank (pos : 0 < v.x) (ha : 0 < A) (hb : 0 < B)
    (hc : 0.375 < C) (lo : -240 ≤ e) (hi : e ≤ 120)
    (h : -8 < e → sideTest turn v d e A ∨ Sector A B C (-rad e) v.x) :
    RawFlank turn v e A C := by
  refine ⟨pos, ha, hc, lo, hi, ?_, ?_⟩
  · intro out
    rcases h (by linarith) with side | sector
    · exact side.test C
    · right
      have he : 0 ≤ rad e := by simpa only [rad_zero] using rad_mono.monotone out
      have hs := sector.left (neg_nonpos.mpr he)
      rw [show 2 * π / 3 + -rad e = rad (120 - e) by unfold rad; ring, neg_neg] at hs
      linarith only [hs]
  · intro near inward
    refine ⟨B, hb, ?_⟩
    rcases h near with side | sector
    · exact side.flip.test B
    · right
      have he : 0 ≤ -rad e := by
        rw [← neg_rad]
        simpa only [rad_zero] using rad_mono.monotone (show 0 ≤ -e by linarith)
      have he' : -rad e ≤ 2 * π / 3 := by
        rw [← neg_rad, show 2 * π / 3 = rad 120 by unfold rad; ring]
        exact rad_mono.monotone (by linarith)
      have hs := sector.middle he he'
      rw [show 2 * π / 3 - -rad e = rad (120 - -e) by unfold rad; ring, ← neg_rad] at hs
      linarith only [hs]

private theorem far_side (hv : Frame v) (ha : 0 < A)
    (h : (toPose v d).Below (cos z) (sin z) (-A)) (hc : cos z ≤ 0) : False :=
  (ha.trans_le (base_bound hv h)).not_ge (mul_nonpos_of_nonneg_of_nonpos v.nonneg hc)

/-- At the left end the outward deviation is −d. -/
theorem leftFlank (hv : Frame v) (lo : -120 ≤ d) (hi : d ≤ 240)
    (h : CentralCut i (toPose v d)) : RawFlank true v (-d) i.a i.c := by
  obtain ⟨pos, large⟩ := h.depth_support hv
  apply make_flank (d := d) pos i.ha i.hb large (by linarith) (by linarith)
  intro near
  rcases h with ha | hb | hc | hs
  · left
    change (toPose v d).Below (cos (0 - rad d)) (sin (0 - rad d)) (-i.a) at ha
    rw [zero_sub, ← neg_rad] at ha
    exact ha
  · exfalso
    apply far_side hv i.hb hb
    change cos (2 * π / 3 - rad d) ≤ 0
    have hl := rad_mono.monotone lo
    have hh := rad_mono.monotone (show d ≤ 8 by linarith)
    unfold rad at *
    apply cos_nonpos_of_pi_div_two_le_of_le <;> linarith only [hl, hh, pi_pos]
  · exfalso
    linarith only [large, support_bound hv hc, v.upper]
  · right
    rw [neg_rad, neg_neg]
    exact hs

/-- At the right end reflection exchanges the two central supports
and reverses the direction of the tangent. -/
theorem rightFlank (hv : Frame v) (lo : -120 ≤ d) (hi : d ≤ 240)
    (h : CentralCut i (toPose v d)) : RawFlank false v (d - 120) i.b i.c := by
  obtain ⟨pos, large⟩ := h.depth_support hv
  apply make_flank (d := d) pos i.hb i.ha large (by linarith) (by linarith)
  intro near
  rcases h with ha | hb | hc | hs
  · exfalso
    apply far_side hv i.ha ha
    change cos (0 - rad d) ≤ 0
    rw [zero_sub, cos_neg]
    have hl := rad_mono.monotone (show 112 ≤ d by linarith)
    have hh := rad_mono.monotone hi
    unfold rad at *
    apply cos_nonpos_of_pi_div_two_le_of_le <;> linarith only [hl, hh, pi_pos]
  · left
    change (toPose v d).Below (cos (2 * π / 3 - rad d)) (sin (2 * π / 3 - rad d)) (-i.b) at hb
    rw [show 2 * π / 3 - rad d = -rad (d - 120) by unfold rad; ring, cos_neg, sin_neg] at hb
    exact hb
  · exfalso
    linarith only [large, support_bound hv hc, v.upper]
  · right
    rw [show -rad (d - 120) = 2 * π / 3 - rad d by unfold rad; ring]
    exact hs.reverse

end TrianglePacking.FourLocal
