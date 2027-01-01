import TrianglePacking.Solid
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Positive barycentric coordinates and the topological interior

The map from the reference triangle sends (a,b) to the point with
weights (a,b,1−a−b). Its linear part has positive definite Gram form
for every unit equilateral triangle, so this map is a homeomorphism.
-/

noncomputable section
namespace TrianglePacking
open Set

private def edgeMap (T : Tri) : Point →ₗ[ℝ] Point :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (T.a - T.c) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (T.b - T.c)

private theorem edgeMap_apply (T : Tri) (z : Point) :
    edgeMap T z = z.1 • (T.a - T.c) + z.2 • (T.b - T.c) := rfl

private theorem edgeMap_norm {T : Tri} (ht : UnitTri T) (z : Point) :
    dot (edgeMap T z) (edgeMap T z) = z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 := by
  obtain ⟨hab, hbc, hca⟩ := ht
  unfold d2 at hab hbc hca
  rw [edgeMap_apply]
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  linear_combination (z.1 ^ 2 + z.1 * z.2) * hca + (z.2 ^ 2 + z.1 * z.2) * hbc -
    (z.1 * z.2) * hab

private theorem edgeMap_injective {T : Tri} (ht : UnitTri T) :
    Function.Injective (edgeMap T) := by
  intro p q h
  have hk : edgeMap T (p - q) = 0 := by rw [map_sub, h, sub_self]
  have hz := edgeMap_norm ht (p - q)
  rw [hk, show dot 0 0 = 0 by simp [dot]] at hz
  apply sub_eq_zero.mp
  apply Prod.ext
  · change (p - q).1 = 0
    nlinarith only [hz, sq_nonneg ((p - q).1 + (p - q).2), sq_nonneg (p - q).2]
  · change (p - q).2 = 0
    nlinarith only [hz, sq_nonneg ((p - q).1 + (p - q).2), sq_nonneg (p - q).1]

private def chart {T : Tri} (ht : UnitTri T) : Point ≃ₜ Point :=
  let L := LinearEquiv.ofBijective (edgeMap T)
    ⟨edgeMap_injective ht, LinearMap.injective_iff_surjective.mp (edgeMap_injective ht)⟩
  L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight T.c)

private theorem chart_apply {T : Tri} (ht : UnitTri T) (z : Point) :
    chart ht z = bary T z.1 z.2 (1 - z.1 - z.2) := by
  change edgeMap T z + T.c = _
  rw [edgeMap_apply]
  apply Prod.ext <;> simp [bary] <;> ring

private def refClosed : Set Point := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
private def refOpen : Set Point := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1}

private theorem ref_interior : interior refClosed = refOpen := by
  let f : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : f ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h ((1, 0) : Point)
    change (1 : ℝ) + 0 = 0 at he
    norm_num at he
  change interior (Prod.fst ⁻¹' Ici (0 : ℝ) ∩
    (Prod.snd ⁻¹' Ici (0 : ℝ) ∩ f ⁻¹' Iic 1)) = _
  rw [interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← (f.isOpenMap_of_ne_zero hf).preimage_interior_eq_interior_preimage f.continuous,
    interior_Ici, interior_Iic]
  rfl

private theorem image_closed {T : Tri} (ht : UnitTri T) :
    chart ht '' refClosed = {x : Point | ClosedTri T x} := by
  ext x
  constructor
  · rintro ⟨z, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨z.1, z.2, 1 - z.1 - z.2, ha, hb, by linarith only [hab], by ring,
      chart_apply ht z⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨(a, b), ⟨ha, hb, show a + b ≤ 1 by linarith⟩, ?_⟩
    rw [chart_apply]
    change bary T a b (1 - a - b) = _
    rw [show 1 - a - b = c by linarith only [hs]]

private theorem image_open {T : Tri} (ht : UnitTri T) :
    chart ht '' refOpen = {x : Point | OpenTri T x} := by
  ext x
  constructor
  · rintro ⟨z, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨z.1, z.2, 1 - z.1 - z.2, ha, hb, by linarith only [hab], by ring,
      chart_apply ht z⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨(a, b), ⟨ha, hb, show a + b < 1 by linarith⟩, ?_⟩
    rw [chart_apply]
    change bary T a b (1 - a - b) = _
    rw [show 1 - a - b = c by linarith only [hs]]

/-- The strictly positive barycentric definition is the ordinary topological
interior of the closed triangle. -/
theorem UnitTri.interior_eq {T : Tri} (ht : UnitTri T) :
    interior {x : Point | ClosedTri T x} = {x : Point | OpenTri T x} := by
  rw [← image_closed ht, ← (chart ht).image_interior, ref_interior, image_open ht]

end TrianglePacking
