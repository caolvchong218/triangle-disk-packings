import TrianglePacking.FourModel
import TrianglePacking.Order
import TrianglePacking.RingBridge
import TrianglePacking.FlankBridge

/-!
# Excluding a center-containing triangle from the Cartesian local data

Order the other three poses by their inward azimuths on the lift
[-2π/3,4π/3]. Their actual projections supply the two flank estimates
and all three intervening arcs of the central-sector argument.
-/
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

private theorem flank_range {d : ℝ} (lo : -(2*π/3) ≤ rad d)
    (hi : rad d ≤ 4*π/3) : -120 ≤ d ∧ d ≤ 240 := by
  constructor
  · apply rad_mono.le_iff_le.mp
    rw [show rad (-120) = -(2*π/3) by unfold rad; ring]
    exact lo
  · apply rad_mono.le_iff_le.mp
    rw [show rad 240 = 4*π/3 by unfold rad; ring]
    exact hi

/-- The lifted poses need not be supplied in order, and the pair
hypotheses impose no prior choice of the separating side. -/
theorem exclude_center {i : ThreeLower.Core} {a b c : ThreeLower.Pose} {r : ℝ}
    (h₀ : 0 ≤ r) (small : r < R₄) (hi : i.Fits r)
    (ha : a.Fits r) (hb : b.Fits r) (hc : c.Fits r)
    (ab : a.Apart b) (ac : a.Apart c) (bc : b.Apart c)
    (la : -(2*π/3) ≤ a.u) (ua : a.u ≤ 4*π/3)
    (lb : -(2*π/3) ≤ b.u) (ub : b.u ≤ 4*π/3)
    (lc : -(2*π/3) ≤ c.u) (uc : c.u ≤ 4*π/3)
    (ia : CentralCut i a) (ib : CentralCut i b) (ic : CentralCut i c) : False := by
  have small_sq : r^2 < R₄^2 := by
    linarith only [mul_pos (sub_pos.mpr small) (show 0 < R₄ + r by linarith only [h₀,small])]
  obtain ⟨l,m,n,lm,mn,⟨lf,ll,lu,li⟩,⟨mf,_,_,_⟩,⟨nf,nl,nu,ni⟩,p,q,s⟩ :=
    orderThree ThreeLower.Pose.u ThreeLower.Pose.Apart
      (fun e => e.Fits r ∧ -(2*π/3) ≤ e.u ∧ e.u ≤ 4*π/3 ∧ CentralCut i e)
      (fun h => Or.symm h) (a := a) (b := b) (c := c)
      ⟨ha,la,ua,ia⟩ ⟨hb,lb,ub,ib⟩ ⟨hc,lc,uc,ic⟩ ab ac bc
  obtain ⟨x,dx,bx,rfl⟩ := ofPose h₀ small lf
  obtain ⟨y,dy,by',rfl⟩ := ofPose h₀ small mf
  obtain ⟨z,dz,bz,rfl⟩ := ofPose h₀ small nf
  have fx := bx.frame small_sq
  have fy := by'.frame small_sq
  have fz := bz.frame small_sq
  have xy : dx ≤ dy := rad_mono.le_iff_le.mp lm
  have yz : dy ≤ dz := rad_mono.le_iff_le.mp mn
  obtain ⟨xl,xu⟩ := flank_range (d := dx) ll lu
  obtain ⟨zl,zu⟩ := flank_range (d := dz) nl nu
  have xz : Arc x z (dy-dx+(dz-dy)) := by
    rw [show dy-dx+(dz-dy) = dz-dx by ring]
    exact arc_of_ordered fx fz (xy.trans yz) q
  let data : CentralData r :=
    ⟨x,y,z,dy-dx,dz-dy,-dx,dz-120,i.a,i.b,i.c,bx,by',bz,by ring,i.total,
      leftFlank fx xl xu li, rightFlank fz zl zu ni,
      arc_of_ordered fx fy xy p, arc_of_ordered fy fz yz s, xz, hi.1, hi.2.1⟩
  exact data.excluded small_sq

end TrianglePacking.FourLocal
