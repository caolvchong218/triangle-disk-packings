import TrianglePacking.Three
import TrianglePacking.Center
import TrianglePacking.Separation

/-! # Three unit equilateral triangles in a disk
Start with any three Cartesian triples of vertices, with pairwise disjoint
interiors and all barycentric convex combinations in the disk. -/
namespace TrianglePacking
open Charts ThreeLower

theorem outside_of_other {T U : Tri} (central : Contains T)
    (sep : Sep T U) (hu : UnitTri U) : Outside U := by
  rcases classify hu with h | h
  · exact h
  · exact (centers_disjoint central h sep).elim

theorem threeLayout {r : ℝ} {T : Fin 3 → Tri} (p : Packing T r) : Layout r := by
  have center : ∀ i j k : Fin 3, Contains (T i) → i ≠ j → i ≠ k → j ≠ k → Layout r := by
    intro i j k ci ij ik jk
    obtain ⟨β,x,xc⟩ := ci
    have a := outside_of_other (T := T i) ⟨β,x,xc⟩ (p.sep ij) (p.2.1 j)
    have b := outside_of_other (T := T i) ⟨β,x,xc⟩ (p.sep ik) (p.2.1 k)
    obtain ⟨e,he,ie⟩ := along_center xc a (p.sep ij)
    obtain ⟨f,hf,if'⟩ := along_center xc b (p.sep ik)
    exact ⟨p.1.le,Or.inr ⟨x,e,f,xc.fits (p.inside i),he.fits (p.inside j),
      hf.fits (p.inside k),ie,if',exterior_apart he hf (p.sep jk)⟩⟩
  rcases classify (p.2.1 0) with ⟨a,ha⟩ | h
  · rcases classify (p.2.1 1) with ⟨b,hb⟩ | h
    · rcases classify (p.2.1 2) with ⟨c,hc⟩ | h
      · exact ⟨p.1.le,Or.inl ⟨a,b,c,ha.fits (p.inside 0),hb.fits (p.inside 1),
          hc.fits (p.inside 2),exterior_apart ha hb (p.sep (by decide)),
          exterior_apart hb hc (p.sep (by decide)),exterior_apart hc ha (p.sep (by decide))⟩⟩
      · exact center 2 0 1 h (by decide) (by decide) (by decide)
    · exact center 1 0 2 h (by decide) (by decide) (by decide)
  · exact center 0 1 2 h (by decide) (by decide) (by decide)

theorem lowerThree {r : ℝ} {T : Fin 3 → Tri} (p : Packing T r) : R₃ ≤ r :=
  lowerThreeCharts (threeLayout p)

/-- No geometric side conditions. The construction and the lower bound
refer to the same Cartesian predicate. -/
theorem optimalThree : IsLeast {r : ℝ | ∃ T : Fin 3 → Tri, Packing T r}
    (3 * (Real.sqrt 3 - Real.sqrt 2)) :=
  ⟨upperThree, fun _ ⟨_,p⟩ => lowerThree p⟩

end TrianglePacking
