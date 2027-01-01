import TrianglePacking.CriticalCenterCut
import TrianglePacking.CriticalCenterFlank
import TrianglePacking.CriticalCenterSector
import TrianglePacking.CriticalPairs
import TrianglePacking.Order

/-!
# Excluding the central case in the optimal four-triangle disk

Sort the three exterior poses by their reversed normal directions on
the central lift. This preserves both the pairwise separations and the
individual central cuts. The outer two poses provide the flanks.
-/
namespace TrianglePacking.FourLocal.Rigid
open Real

private theorem flankRange {d : ℝ} (lo : -(2*π/3) ≤ rad d)
    (hi : rad d ≤ 4*π/3) : -120 ≤ d ∧ d ≤ 240 := by
  constructor
  · apply rad_mono.le_iff_le.mp
    rw [show rad (-120) = -(2*π/3) by unfold rad; ring]
    exact lo
  · apply rad_mono.le_iff_le.mp
    rw [show rad 240 = 4*π/3 by unfold rad; ring]
    exact hi

/-- No triangle can contain the center in its interior at radius R₄. -/
theorem excludeCenter {i : ThreeLower.Core} {a b c : ThreeLower.Pose} (hi : i.Fits R₄)
    (ha : a.Fits R₄) (hb : b.Fits R₄) (hc : c.Fits R₄)
    (ab : a.Apart b) (ac : a.Apart c) (bc : b.Apart c)
    (la : -(2*π/3) ≤ a.u) (ua : a.u ≤ 4*π/3)
    (lb : -(2*π/3) ≤ b.u) (ub : b.u ≤ 4*π/3)
    (lc : -(2*π/3) ≤ c.u) (uc : c.u ≤ 4*π/3)
    (ia : CentralCut i a) (ib : CentralCut i b) (ic : CentralCut i c) : False := by
  obtain ⟨l,m,n,lm,mn,⟨lf,ll,lu,li⟩,⟨mf,_,_,_⟩,⟨nf,nl,nu,ni⟩,p,q,s⟩ :=
    orderThree ThreeLower.Pose.u ThreeLower.Pose.Apart
      (fun e => e.Fits R₄ ∧ -(2*π/3) ≤ e.u ∧ e.u ≤ 4*π/3 ∧ CentralCut i e)
      (fun h => Or.symm h) (a := a) (b := b) (c := c)
      ⟨ha,la,ua,ia⟩ ⟨hb,lb,ub,ib⟩ ⟨hc,lc,uc,ic⟩ ab ac bc
  obtain ⟨x,dx,bx,rfl⟩ := ofPose lf
  obtain ⟨y,dy,by',rfl⟩ := ofPose mf
  obtain ⟨z,dz,bz,rfl⟩ := ofPose nf
  have xy : dx ≤ dy := rad_mono.le_iff_le.mp lm
  have yz : dy ≤ dz := rad_mono.le_iff_le.mp mn
  obtain ⟨xl,xu⟩ := flankRange (d := dx) ll lu
  obtain ⟨zl,zu⟩ := flankRange (d := dz) nl nu
  have xz : FullArc x z (dy-dx+(dz-dy)) := by
    rw [show dy-dx+(dz-dy) = dz-dx by ring]
    exact arc_of_ordered bx bz (xy.trans yz) q
  have sector : CenterSector x y z (dy-dx) (dz-dy) (-dx) (dz-120) i.a i.b i.c :=
    ⟨by ring,i.total,ofRawFlank (leftFlank bx xl xu li) bx,
      ofRawFlank (rightFlank bz zl zu ni) bz,
      (arc_of_ordered bx by' xy p).pair bx by', (arc_of_ordered by' bz yz s).pair by' bz,
      xz.pair bx bz,hi.1,hi.2.1⟩
  exact sector.excluded

end TrianglePacking.FourLocal.Rigid
