import TrianglePacking.Four
import TrianglePacking.Center
import TrianglePacking.Separation
import TrianglePacking.CentralBridge

/-! # Four unit equilateral triangles in a disk
All auxiliary positions and orderings are constructed from a Cartesian
packing. The statement does not specify which sides, if any, touch. -/
namespace TrianglePacking
open Real Charts ThreeLower FourLocal

private theorem centralFour {r : ℝ} {T : Fin 4 → Tri} (p : Packing T r)
    (small : r < R₄) (i j k l : Fin 4) (ci : Contains (T i))
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    False := by
  have smallSq : r^2 < 1 := by
    have s : r^2 < R₄^2 := by
      linarith only [mul_pos (sub_pos.mpr small) (show 0 < R₄ + r by linarith [p.1])]
    exact s.trans (radius_bound.trans (by norm_num))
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
  exact exclude_center p.1.le small (xc.fits (p.inside i)) (ha.fits (p.inside j))
    (hb.fits (p.inside k)) (hc.fits (p.inside l))
    (exterior_apart ha hb (p.sep jk)) (exterior_apart ha hc (p.sep jl))
    (exterior_apart hb hc (p.sep kl)) la ua lb ub lc uc ia ib ic

private theorem outerLift {T : Tri} (h : Outside T) :
    ∃ e : Pose, Exterior T 0 e ∧ 0 ≤ e.u ∧ e.u ≤ 2*π := by
  obtain ⟨e,he⟩ := h
  obtain ⟨a,ha,l,u⟩ := he.recenter 0 0
  exact ⟨a,ha,l,by linarith⟩

theorem lowerFour {r : ℝ} {T : Fin 4 → Tri} (p : Packing T r) : R₄ ≤ r := by
  by_contra! small
  have out : ∀ m : Fin 4, Outside (T m) := by
    intro m
    rcases classify (p.2.1 m) with outer | central
    · exact outer
    · exfalso
      fin_cases m
      · exact centralFour p small 0 1 2 3 central (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact centralFour p small 1 0 2 3 central (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact centralFour p small 2 0 1 3 central (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact centralFour p small 3 0 1 2 central (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
  obtain ⟨a,ha,la,ua⟩ := outerLift (out 0)
  obtain ⟨b,hb,lb,ub⟩ := outerLift (out 1)
  obtain ⟨c,hc,lc,uc⟩ := outerLift (out 2)
  obtain ⟨d,hd,ld,ud⟩ := outerLift (out 3)
  exact exclude_ring p.1.le small (ha.fits (p.inside 0)) (hb.fits (p.inside 1))
    (hc.fits (p.inside 2)) (hd.fits (p.inside 3))
    (exterior_apart ha hb (p.sep (by decide))) (exterior_apart ha hc (p.sep (by decide)))
    (exterior_apart ha hd (p.sep (by decide))) (exterior_apart hb hc (p.sep (by decide)))
    (exterior_apart hb hd (p.sep (by decide))) (exterior_apart hc hd (p.sep (by decide)))
    la ua lb ub lc uc ld ud

/-- The exact minimum, with the quartic and its isolating interval explicit. -/
theorem optimalFour : IsLeast {r : ℝ | ∃ T : Fin 4 → Tri, Packing T r} R₄ :=
  ⟨upperFour, fun _ ⟨_,p⟩ => lowerFour p⟩

theorem optimalFour_explicit :
    ∃! w : ℝ, (13/100 < w ∧ w < 14/100 ∧ w^4 + 30*w^2 - 72*w + 9 = 0) ∧
      IsLeast {r : ℝ | ∃ T : Fin 4 → Tri, Packing T r} (Real.sqrt 3 / 2 * (1+w)) := by
  refine ⟨w₄, ⟨w₄_spec,optimalFour⟩, ?_⟩
  exact fun _ hw => root₄_unique hw.1 w₄_spec

end TrianglePacking
