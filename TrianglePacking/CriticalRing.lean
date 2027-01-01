import TrianglePacking.CriticalCycle
import TrianglePacking.CriticalPlacement
import TrianglePacking.CriticalArc

/-! # Cyclic order with Cartesian labels
We sort the original indices by angle, keeping the actual triangle
associated to each index. Rotation of the cyclic order preserves the
placement proof, including the wrap-around arc. -/
namespace TrianglePacking.FourLocal.Rigid
open Real Charts ThreeLower
open TrianglePacking.Cycle (Normal)

variable {T : Fin 4 → Tri} {a b c d : Normal} {α β γ δ : ℝ}

theorem Ring.finish (h : Ring a b c d α β γ δ) (f : Placed T a b c d α β γ δ) :
    NormalFour T := by
  rcases le_or_gt α 120 with h1 | h1
  · rcases le_or_gt β 120 with h2 | h2
    · rcases le_or_gt γ 120 with h3 | h3
      · rcases le_or_gt δ 120 with h4 | h4
        · exact (h.allSmall h1 h2 h3 h4).elim
        · exact f.finish (h.lastLarge h4)
      · exact f.rotate.rotate.rotate.finish (h.rotate.rotate.rotate.lastLarge h3)
    · exact f.rotate.rotate.finish (h.rotate.rotate.lastLarge h2)
  · exact f.rotate.finish (h.rotate.lastLarge h1)

/-- Package exactly the eight required directed arcs, preserving the
original labels of the four input triangles. -/
private theorem ordered
    (localPair : ∀ {v w : Normal} {g : ℝ}, FullArc v w g → OnDisk v → OnDisk w → Pair v w g)
    (p : Packing T R₄) (i j k l : Fin 4)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {e f m n : Pose} (fe : Exterior (T i) 0 e) (ff : Exterior (T j) 0 f)
    (fm : Exterior (T k) 0 m) (fn' : Exterior (T l) 0 n)
    (lo : 0 ≤ e.u) (ef : e.u ≤ f.u) (fm' : f.u ≤ m.u) (mn : m.u ≤ n.u)
    (hi : n.u ≤ 2*π) : NormalFour T := by
  obtain ⟨v,A,hv,rfl⟩ := ofPose (fe.fits (p.inside i))
  obtain ⟨w,B,hw,rfl⟩ := ofPose (ff.fits (p.inside j))
  obtain ⟨x,C,hx,rfl⟩ := ofPose (fm.fits (p.inside k))
  obtain ⟨y,D,hy,rfl⟩ := ofPose (fn'.fits (p.inside l))
  have da : A ≤ B := rad_mono.le_iff_le.mp ef
  have db : B ≤ C := rad_mono.le_iff_le.mp fm'
  have dc : C ≤ D := rad_mono.le_iff_le.mp mn
  have left : 0 ≤ A := rad_mono.le_iff_le.mp (by rw [rad_zero]; exact lo)
  have right : D ≤ 360 := rad_mono.le_iff_le.mp (by
    rw [show rad 360 = 2*π by unfold rad; ring]; exact hi)
  have main : Placed T v w x y (B-A) (C-B) (D-C) (A+360-D) :=
    ⟨i,j,k,l,A,B,C,D,ij,ik,il,jk,jl,kl,fe,ff,fm,fn',rfl,rfl,rfl,rfl⟩
  have ac := exterior_apart fe fm (p.sep ik)
  have bd := exterior_apart ff fn' (p.sep jl)
  have pack : Ring v w x y (B-A) (C-B) (D-C) (A+360-D) := by
    refine ⟨by ring,localPair (arc_of_ordered hv hw da (exterior_apart fe ff (p.sep ij))) hv hw,
      localPair (arc_of_ordered hw hx db (exterior_apart ff fm (p.sep jk))) hw hx,
      localPair (arc_of_ordered hx hy dc (exterior_apart fm fn' (p.sep kl))) hx hy,?_,?_,?_,?_,?_⟩
    · have ad := exterior_apart fe fn' (p.sep il)
      exact localPair (arc_of_ordered hy hv (by linarith)
        (apart_add_right.mpr (apart_comm.mp ad))) hy hv
    · rw [show B-A+(C-B) = C-A by ring]
      exact localPair (arc_of_ordered hv hx (da.trans db) ac) hv hx
    · rw [show C-B+(D-C) = D-B by ring]
      exact localPair (arc_of_ordered hw hy (db.trans dc) bd) hw hy
    · rw [show D-C+(A+360-D) = A+360-C by ring]
      exact localPair (arc_of_ordered hx hv (by linarith)
        (apart_add_right.mpr (apart_comm.mp ac))) hx hv
    · rw [show A+360-D+(B-A) = B+360-D by ring]
      exact localPair (arc_of_ordered hy hw (by linarith)
        (apart_add_right.mpr (apart_comm.mp bd))) hy hw
  exact pack.finish main

theorem exteriorNormal
    (localPair : ∀ {v w : Normal} {g : ℝ}, FullArc v w g → OnDisk v → OnDisk w → Pair v w g)
    (p : Packing T R₄) (outside : ∀ i, Outside (T i)) : NormalFour T := by
  have all : ∀ i, ∃ e : Pose, Exterior (T i) 0 e ∧ 0 ≤ e.u ∧ e.u ≤ 2*π := by
    intro i
    obtain ⟨a,ha⟩ := outside i
    obtain ⟨e,he,lo,hi⟩ := ha.recenter 0 0
    exact ⟨e,he,lo,by linarith only [hi]⟩
  choose e he using all
  obtain ⟨i,j,k,l,ef,fm,mn,_,_,_,_,ij,ik,il,jk,jl,kl⟩ :=
    orderFour (fun i => (e i).u) (fun i j => i ≠ j) (fun _ => True) (fun h => Ne.symm h)
      (a := 0) (b := 1) (c := 2) (d := 3)
      trivial trivial trivial trivial (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  exact ordered localPair p i j k l ij ik il jk jl kl (he i).1 (he j).1 (he k).1 (he l).1
    (he i).2.1 ef fm mn (he l).2.2

end TrianglePacking.FourLocal.Rigid
