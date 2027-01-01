import TrianglePacking.Angles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Unit normals and the unsigned angle from one normal to the negative
of another. The real arguments are arbitrary lifts in radians. -/
namespace TrianglePacking.ThreeLower
open Real

noncomputable def supplement (u v : ℝ) := Real.arccos (-Real.cos (u-v))

noncomputable def normal (u : ℝ) : Point := (Real.cos u, Real.sin u)

theorem supplement_cos (u v : ℝ) : cos (supplement u v) = -cos (u-v) := by
  apply Real.cos_arccos
  · exact neg_le_neg (Real.cos_le_one _)
  · exact neg_le.mp (Real.neg_one_le_cos _)

theorem supplement_sin (u v : ℝ) : sin (supplement u v) = |sin (u-v)| := by
  rw [supplement, Real.sin_arccos, neg_sq,
      show 1 - cos (u-v) ^ 2 = sin (u-v) ^ 2 from
        sub_eq_of_eq_add (Real.sin_sq_add_cos_sq _).symm,
      Real.sqrt_sq_eq_abs]

theorem supplement_range (u v : ℝ) :
    0 ≤ supplement u v ∧ supplement u v ≤ π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem supplement_symm (u v : ℝ) : supplement u v = supplement v u := by
  unfold supplement
  rw [← neg_sub v u, Real.cos_neg]

theorem normal_unit (u : ℝ) : dot (normal u) (normal u) = 1 := by
  simpa only [dot, normal, sq] using Real.cos_sq_add_sin_sq u

theorem normal_dot (u v : ℝ) : dot (normal u) (normal v) = -cos (supplement u v) := by
  rw [supplement_cos, neg_neg, Real.cos_sub]
  rfl

/-- Passing to the shorter circular distance can only shorten a real lift. -/
private theorem angle_le_lift (u v : ℝ) : π - supplement u v ≤ |u-v| := by
  rw [supplement, Real.arccos_neg, sub_sub_cancel]
  rcases le_total |u-v| π with h | h
  · exact le_of_eq (by rw [← Real.cos_abs (u-v), Real.arccos_cos (abs_nonneg _) h])
  · exact (Real.arccos_le_pi _).trans h

theorem supplement_span (u v z w : ℝ) :
    π - supplement u v ≤ |w-z| + |u-z| + |v-w| := by
  have h := abs_sub_le u z v
  have k := abs_sub_le z w v
  rw [abs_sub_comm z w, abs_sub_comm w v] at k
  linarith only [angle_le_lift u v, h, k]

end TrianglePacking.ThreeLower
