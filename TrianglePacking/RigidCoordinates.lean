import TrianglePacking.Results
import TrianglePacking.Hull

/-!
# Orthogonal coordinates for comparing side charts

The coordinates use an arbitrary initial normal and a sign for the tangent.
The sign reverses the two endpoints of a side when it equals −1.
-/

noncomputable section
namespace TrianglePacking.Rigid
open Charts ThreeLower Real

variable {T U : Tri} {φ ψ s r α A z : ℝ}

private def encode (φ s : ℝ) (x : Point) : Point :=
  (dot (normal φ) x, s * dot (frameTangent (normal φ)) x)

private def decode (φ s : ℝ) (x : Point) : Point :=
  (cos φ * x.1 - sin φ * (s * x.2), sin φ * x.1 + cos φ * (s * x.2))

/-- Coordinates in a rotated, possibly reflected, orthonormal frame. -/
def axes (φ s : ℝ) (hs : s = 1 ∨ s = -1) : Point ≃ Point where
  toFun := encode φ s
  invFun := decode φ s
  left_inv := by
    intro x
    rcases hs with rfl | rfl <;> apply Prod.ext <;>
      simp only [encode, decode, dot, normal, frameTangent]
    all_goals first | linear_combination x.1 * sin_sq_add_cos_sq φ
                    | linear_combination x.2 * sin_sq_add_cos_sq φ
  right_inv := by
    intro x
    rcases hs with rfl | rfl <;> apply Prod.ext <;>
      simp only [encode, decode, dot, normal, frameTangent]
    all_goals first | linear_combination x.1 * sin_sq_add_cos_sq φ
                    | linear_combination x.2 * sin_sq_add_cos_sq φ

theorem axes_zero (hs : s = 1 ∨ s = -1) : axes φ s hs 0 = 0 := by
  change encode φ s 0 = _
  simp [encode, dot]

theorem axes_d2 (hs : s = 1 ∨ s = -1) (x y : Point) :
    d2 (axes φ s hs x) (axes φ s hs y) = d2 x y := by
  change d2 (encode φ s x) (encode φ s y) = _
  rcases hs with rfl | rfl <;> simp only [d2, encode, dot, normal, frameTangent] <;>
    linear_combination ((x.1 - y.1)^2 + (x.2 - y.2)^2) * sin_sq_add_cos_sq φ

private theorem axes_mix (hs : s = 1 ∨ s = -1) (a b : ℝ) (x y : Point) :
    axes φ s hs (a • x + b • y) = a • axes φ s hs x + b • axes φ s hs y := by
  change encode φ s (a • x + b • y) = a • encode φ s x + b • encode φ s y
  apply Prod.ext <;> simp [encode, dot] <;> ring

private theorem axes_add (hs : s = 1 ∨ s = -1) (x : Point) :
    axes (φ + s * α) s hs x = axes α 1 (Or.inl rfl) (axes φ s hs x) := by
  change encode (φ + s * α) s x = encode α 1 (encode φ s x)
  rcases hs with rfl | rfl <;> apply Prod.ext <;>
    simp [encode, dot, normal, frameTangent, cos_add, sin_add] <;> ring

private theorem vertex_test (hs : s = 1 ∨ s = -1) (h : Chart T φ A (s * z))
    (P : Point → Prop) :
    AllV T (fun x => P (axes φ s hs x)) ↔
    P (A, z + 1 / 2) ∧ P (A, z - 1 / 2) ∧ P (A - H, z) := by
  obtain ⟨U, sameTU, _, hU⟩ := h
  refine (sameTU _).trans ((hU.coords_iff (fun a b => P (a, s * b))).trans ?_)
  rcases hs with rfl | rfl
  · simp
  · rw [show (-1 : ℝ) * (-1 * z + 1 / 2) = z - 1 / 2 by ring,
      show (-1 : ℝ) * (-1 * z - 1 / 2) = z + 1 / 2 by ring,
      show (-1 : ℝ) * (-1 * z) = z by ring]
    exact and_left_comm

/-- Compare tests after changing the common initial normal, independently
of which of the three sides supplied the chart. -/
private theorem offset_test (hs : s = 1 ∨ s = -1)
    (h : Chart T (φ + s * α) A (s * z)) (P : Point → Prop) :
    AllV T (fun x => P (axes φ s hs x)) ↔
      P ((axes α 1 (Or.inl rfl)).symm (A, z + 1 / 2)) ∧
      P ((axes α 1 (Or.inl rfl)).symm (A, z - 1 / 2)) ∧
      P ((axes α 1 (Or.inl rfl)).symm (A - H, z)) := by
  have v := vertex_test hs h (fun x => P ((axes α 1 (Or.inl rfl)).symm x))
  simp only [axes_add hs, Equiv.symm_apply_apply] at v
  exact v

/-- Change from the first oriented frame to the second. -/
def motion (φ ψ s r : ℝ) (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) : Point ≃ Point :=
  (axes φ s hs).trans (axes ψ r hr).symm

theorem motion_zero (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) :
    motion φ ψ s r hs hr 0 = 0 := by
  apply (axes ψ r hr).injective
  simp only [motion, Equiv.trans_apply, Equiv.apply_symm_apply, axes_zero]

theorem motion_d2 (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) (x y : Point) :
    d2 (motion φ ψ s r hs hr x) (motion φ ψ s r hs hr y) = d2 x y := by
  rw [← axes_d2 (φ := ψ) hr]
  simp only [motion, Equiv.trans_apply, Equiv.apply_symm_apply, axes_d2]

private theorem motion_mix (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1)
    (a b : ℝ) (x y : Point) :
    motion φ ψ s r hs hr (a • x + b • y) =
      a • motion φ ψ s r hs hr x + b • motion φ ψ s r hs hr y := by
  apply (axes ψ r hr).injective
  simp only [motion, Equiv.trans_apply, axes_mix, Equiv.apply_symm_apply]

private theorem into_closed (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1)
    (ht : Chart T (φ + s * α) A (s * z)) (hu : Chart U (ψ + r * α) A (r * z))
    {x : Point} (hx : ClosedTri T x) : ClosedTri U (motion φ ψ s r hs hr x) := by
  let P := fun y => ClosedTri U ((axes ψ r hr).symm y)
  have verts : AllV T (fun p => ClosedTri U (motion φ ψ s r hs hr p)) := by
    apply (offset_test hs ht P).mpr
    apply (offset_test hr hu P).mp
    simpa only [P, Equiv.symm_apply_apply] using closedTri_vertices U
  let S := {p | ClosedTri U (motion φ ψ s r hs hr p)}
  have hS : Convex ℝ S := by
    rw [convex_iff_add_mem]
    intro p hp q hq a b ha hb hab
    change ClosedTri U (motion φ ψ s r hs hr (a • p + b • q))
    rw [motion_mix]
    exact (convex_iff_add_mem.mp (closedTri_convex U)) hp hq ha hb hab
  have sub : ({T.a, T.b, T.c} : Set Point) ⊆ S :=
    Set.insert_subset_iff.mpr ⟨verts.1,
      Set.insert_subset_iff.mpr ⟨verts.2.1, Set.singleton_subset_iff.mpr verts.2.2⟩⟩
  apply (convexHull_min sub hS : convexHull ℝ ({T.a, T.b, T.c} : Set Point) ⊆ S)
  rw [← closedTri_eq_hull]
  exact hx

theorem match_chart (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1)
    (ht : Chart T (φ + s * α) A (s * z)) (hu : Chart U (ψ + r * α) A (r * z))
    (x : Point) : ClosedTri T x ↔ ClosedTri U (motion φ ψ s r hs hr x) := by
  refine ⟨into_closed hs hr ht hu, fun hx => ?_⟩
  have h := into_closed hr hs hu ht hx
  simpa only [motion, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h

end TrianglePacking.Rigid
