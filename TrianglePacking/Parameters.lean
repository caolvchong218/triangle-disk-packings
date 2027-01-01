import TrianglePacking.Geometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-! Exact parameter choices. The isolating interval for the quartic uses only rationals. -/
noncomputable section
namespace TrianglePacking

def H : ℝ := Real.sqrt 3 / 2
def q₃ : ℝ := 5 - 2 * Real.sqrt 6
def R₃ : ℝ := 3 * (Real.sqrt 3 - Real.sqrt 2)

theorem H_sq : H ^ 2 = 3 / 4 := by
  unfold H
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem H_pos : 0 < H := half_pos (Real.sqrt_pos.mpr (by norm_num))

theorem H_bounds : 0.86602 < H ∧ H < 0.86603 := by
  constructor
  · by_contra! bad
    nlinarith only [H_sq, mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ 0.86602 + H by linarith [H_pos])]
  · by_contra! bad
    nlinarith only [H_sq, mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ H + 0.86603 by linarith [H_pos])]

theorem q₃_eq : q₃ ^ 2 - 10 * q₃ + 1 = 0 := by
  unfold q₃
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

theorem q₃_bounds : 0.10102 < q₃ ∧ q₃ < 0.10103 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have hp := Real.sqrt_nonneg 6
  unfold q₃
  constructor
  · by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 6 - 2.44949 by linarith)
      (show 0 ≤ Real.sqrt 6 + 2.44949 by linarith)]
  · by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ 2.449485 - Real.sqrt 6 by linarith)
      (show 0 ≤ 2.449485 + Real.sqrt 6 by linarith)]

theorem R₃_eq : R₃ = H * (1 + q₃) := by
  have h : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      show (3:ℝ) * 6 = 3 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3 ^ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  unfold R₃ H q₃
  linear_combination h

def quartic (w : ℝ) : ℝ := w^4 + 30*w^2 - 72*w + 9
def IsRoot₄ (w : ℝ) : Prop := 13/100 < w ∧ w < 14/100 ∧ quartic w = 0

theorem root₄_exists :
    ∃ w : ℝ, 0.13229695665526 < w ∧ w < 0.13229695665528 ∧ quartic w = 0 := by
  have hc : Continuous quartic := by
    unfold quartic
    exact (((continuous_id.pow 4).add (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul continuous_id)).add continuous_const
  obtain ⟨w, h, eq⟩ := intermediate_value_Ioo'
      (by norm_num : (0.13229695665526:ℝ) ≤ 0.13229695665528)
      hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (quartic 0.13229695665528)
        (quartic 0.13229695665526) by constructor <;> norm_num [quartic])
  exact ⟨w, h.1, h.2, eq⟩

private theorem decreasing {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 14/100) :
    quartic b < quartic a := by
  have hs : 0 < a + b := by linarith
  have hs' : a + b < 0.28 := by linarith
  have h₂ : a^2 + b^2 < 2 := by
    nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 + a by linarith),
      mul_pos (show 0 < 1 - b by linarith) (show 0 < 1 + b by linarith)]
  have hf : 0 < 72 - (a+b)*(a^2+b^2+30) := by
    nlinarith only [mul_pos hs (show 0 < 2 - (a^2+b^2) by linarith), hs']
  unfold quartic
  nlinarith only [mul_pos (sub_pos.mpr hab) hf]

theorem root₄_unique {a b : ℝ} (ha : IsRoot₄ a) (hb : IsRoot₄ b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have h' := decreasing (by linarith [ha.1] : 0 < a) h hb.2.1
    linarith [ha.2.2, hb.2.2]
  · exact h
  · have h' := decreasing (by linarith [hb.1] : 0 < b) h ha.2.1
    linarith [ha.2.2, hb.2.2]

def w₄ := Classical.choose root₄_exists
def R₄ := H * (1 + w₄)

theorem w₄_spec : IsRoot₄ w₄ := by
  have h : 0.13229695665526 < w₄ ∧ w₄ < 0.13229695665528 ∧ quartic w₄ = 0 :=
    Classical.choose_spec root₄_exists
  exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2⟩

end TrianglePacking
