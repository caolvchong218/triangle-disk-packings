import TrianglePacking.CriticalCenter
import TrianglePacking.CriticalRing

/-! # Uniqueness of the four-triangle optimum

The case in which a triangle contains the center strictly is impossible.
In the exterior case the directed arcs determine all four normal frames.
-/
namespace TrianglePacking
open Real Charts ThreeLower FourLocal
open FourLocal.Rigid (excludeCenter exteriorNormal FullArc)

private theorem noCentralAtFour {T : Fin 4 → Tri} (p : Packing T R₄)
    (i j k l : Fin 4) (ci : Contains (T i))
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    False := by
  have smallSq : R₄^2 < 1 := radius_bound.trans (by norm_num)
  obtain ⟨β,x,xc⟩ := ci
  have other : ∀ m : Fin 4, i ≠ m → ∃ e : Pose, Exterior (T m) β e ∧
      -(2*π/3) ≤ e.u ∧ e.u ≤ 4*π/3 ∧ CentralCut x e := by
    intro m ne
    rcases classify (p.2.1 m) with ⟨e,he⟩ | cm
    · obtain ⟨f,g,h₁,h₂⟩ := he.recenter β (-(2*π/3))
      have h₃ : f.u ≤ 4*π/3 := by linarith
      exact ⟨f,g,h₁,h₃,central_cut xc g (p.sep ne) h₁ h₃ (g.fits (p.inside m)) smallSq⟩
    · exact (centers_disjoint (T := T i) ⟨β,x,xc⟩ cm (p.sep ne)).elim
  obtain ⟨a,ha,la,ua,ia⟩ := other j ij
  obtain ⟨b,hb,lb,ub,ib⟩ := other k ik
  obtain ⟨c,hc,lc,uc,ic⟩ := other l il
  exact excludeCenter (xc.fits (p.inside i)) (ha.fits (p.inside j))
    (hb.fits (p.inside k)) (hc.fits (p.inside l))
    (exterior_apart ha hb (p.sep jk)) (exterior_apart ha hc (p.sep jl))
    (exterior_apart hb hc (p.sep kl)) la ua lb ub lc uc ia ib ic

theorem normalFour (T : Fin 4 → Tri) (p : Packing T R₄) : NormalFour T := by
  apply exteriorNormal FullArc.pair p
  intro m
  rcases classify (p.2.1 m) with outer | central
  · exact outer
  · exfalso
    fin_cases m
    · exact noCentralAtFour p 0 1 2 3 central (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact noCentralAtFour p 1 0 2 3 central (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact noCentralAtFour p 2 0 1 3 central (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact noCentralAtFour p 3 0 1 2 central (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)

/-- Any two optimal packings of four triangles agree under a single
Euclidean isometry of the whole plane and a relabeling of the triangles. -/
theorem uniqueFour {T U : Fin 4 → Tri} {c d : Point}
    (ht : PackingAt T c R₄) (hu : PackingAt U d R₄) :
    ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin 4)), g c = d ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) :=
  rigid_four_of_normal normalFour ht hu

end TrianglePacking
