import TrianglePacking.Separation

/-!
# The closed triangle is the convex hull of its three vertices

Combine the first two barycentric weights, then combine that point with
the third vertex. The zero-denominator case is exactly the third vertex.
This identification does not require the triangle to be nondegenerate.
-/

namespace TrianglePacking
open Set

/-- The barycentric definition agrees with Mathlib's convex hull. -/
theorem closedTri_eq_hull (T : Tri) :
    {x : Point | ClosedTri T x} = convexHull ℝ ({T.a, T.b, T.c} : Set Point) := by
  apply Set.Subset.antisymm
  · let S : Set Point := {T.a, T.b, T.c}
    have va : T.a ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have vb : T.b ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have vc : T.c ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have mix := convex_iff_add_mem.mp (convex_convexHull ℝ S)
    rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hzero | hpos
    · have h₁ : a = 0 := by linarith only [hzero, ha, hb]
      have h₂ : b = 0 := by linarith only [hzero, ha, hb]
      have h₃ : c = 1 := by linarith only [hs, hzero]
      rw [h₁, h₂, h₃, show bary T 0 0 1 = T.c by simp [bary]]
      exact vc
    · have mid := mix va vb (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
      have point := mix mid vc hpos.le hc hs
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ a hpos.ne',
        mul_div_cancel₀ b hpos.ne'] at point
      exact point
  · apply convexHull_min _ (closedTri_convex T)
    obtain ⟨ha, hb, hc⟩ := closedTri_vertices T
    exact insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩

end TrianglePacking
