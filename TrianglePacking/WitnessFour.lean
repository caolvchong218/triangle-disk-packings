import TrianglePacking.Geometry
import Mathlib.Tactic.LinearCombination

/-!
# An explicit packing of four triangles

The vertices are in the order given in §1 of the manuscript. Only the
quartic equation and a coarse rational bracket for its root are needed.
-/

namespace TrianglePacking.Four

/-- The relative position of the origin along the shared edge PQ. -/
noncomputable def q (w : ℝ) : ℝ := w * (1 - w) / (3 - w)

noncomputable def A (H w : ℝ) : Tri :=
  ⟨(H * w, 1 / 2), (H * w, -1 / 2), (H * (1 + w), 0)⟩

noncomputable def B (H w : ℝ) : Tri :=
  ⟨(H * w, w / 2 - q w), (H * w - H, w / 2 - q w - 1 / 2),
    (H * w, w / 2 - q w - 1)⟩

noncomputable def C (H w : ℝ) : Tri :=
  ⟨(H * q w, -(q w) / 2), (H * q w - H, 1 / 2 - q w / 2),
    (H * q w, 1 - q w / 2)⟩

noncomputable def D (H w : ℝ) : Tri :=
  ⟨(H * q w, -(q w) / 2), (H * q w - H, 1 / 2 - q w / 2),
    (H * q w - H, -1 / 2 - q w / 2)⟩

private theorem sides {H w : ℝ} (hH : H ^ 2 = 3 / 4) :
    UnitTri (A H w) ∧ UnitTri (B H w) ∧ UnitTri (C H w) ∧ UnitTri (D H w) := by
  simp only [UnitTri, A, B, C, D, d2]
  repeat' apply And.intro
  all_goals first | ring1 | linear_combination hH

/-- The identity for the squared radius in §1, with the denominator cleared
before using the quartic. -/
private theorem radius_sq {H w : ℝ} (hH : H ^ 2 = 3 / 4)
    (hw : w ^ 4 + 30 * w ^ 2 - 72 * w + 9 = 0)
    (hd : 3 - w ≠ 0) (he : (3 - w) * q w = w * (1 - w)) :
    (H * (1 + w)) ^ 2 = 1 - q w + (q w) ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination (3 - w) ^ 2 * (1 + w) ^ 2 * hH - hw / 4 +
    (3 - w - (3 - w) * q w - w * (1 - w)) * he

private theorem containment {H w : ℝ} (hH : H ^ 2 = 3 / 4)
    (hlo : 13 / 100 < w) (hhi : w < 14 / 100)
    (he : (3 - w) * q w = w * (1 - w)) (hq : 0 < q w) (hqw : q w < w)
    (hR : (H * (1 + w)) ^ 2 = 1 - q w + (q w) ^ 2) :
    Inside (A H w) (H * (1 + w)) ∧ Inside (B H w) (H * (1 + w)) ∧
    Inside (C H w) (H * (1 + w)) ∧ Inside (D H w) (H * (1 + w)) := by
  have ht : (H * w) ^ 2 = 3 / 4 * w ^ 2 := by rw [mul_pow, hH]
  have hM : (H * w - H) ^ 2 = 3 / 4 * (w - 1) ^ 2 := by
    linear_combination (w - 1) ^ 2 * hH
  have hP : (H * q w) ^ 2 = 3 / 4 * (q w) ^ 2 := by rw [mul_pow, hH]
  have hQ : (H * q w - H) ^ 2 = 3 / 4 * (q w - 1) ^ 2 := by
    linear_combination (q w - 1) ^ 2 * hH
  constructor
  · have hA : (H * (1 + w)) ^ 2 = 3 / 4 * (1 + w) ^ 2 := by rw [mul_pow, hH]
    simp only [Inside, AllV, A, dot, ← sq, hA, ht]
    repeat' apply And.intro
    all_goals linarith only [hlo]
  · simp only [Inside, AllV, B, C, D, dot, ← sq, hR, ht, hM, hP, hQ]
    repeat' apply And.intro
    all_goals linarith only [he, hq, hqw, hhi]

private theorem separation {H w : ℝ} (hpos : 0 < H) (hqw : q w < w) :
    Sep (A H w) (B H w) ∧ Sep (A H w) (C H w) ∧ Sep (A H w) (D H w) ∧
    Sep (B H w) (C H w) ∧ Sep (B H w) (D H w) ∧ Sep (C H w) (D H w) := by
  have hut : H * q w < H * w := mul_lt_mul_of_pos_left hqw hpos
  -- Three lines suffice: x = t, -x/2 + Hy = -u and the line through P and Q.
  refine ⟨⟨(-1, 0), by norm_num, -(H * w), ?_, ?_⟩,
          ⟨(-1, 0), by norm_num, -(H * w), ?_, ?_⟩,
          ⟨(-1, 0), by norm_num, -(H * w), ?_, ?_⟩,
          ⟨(-1 / 2, H), by norm_num, -(H * q w), ?_, ?_⟩,
          ⟨(-1 / 2, H), by norm_num, -(H * q w), ?_, ?_⟩,
          ⟨(-1 / 2, -H), by norm_num, 0, ?_, ?_⟩⟩
  all_goals
    simp only [AllV, A, B, C, D, dot]
    repeat' apply And.intro
    all_goals linarith only [hpos, hut]

/-- Feasibility at the four-triangle radius, including all six pairs. -/
theorem feasible {H w : ℝ} (hH : H ^ 2 = 3 / 4) (hpos : 0 < H)
    (hw : w ^ 4 + 30 * w ^ 2 - 72 * w + 9 = 0)
    (hlo : 13 / 100 < w) (hhi : w < 14 / 100) :
    UnitTri (A H w) ∧ UnitTri (B H w) ∧ UnitTri (C H w) ∧ UnitTri (D H w) ∧
    Inside (A H w) (H * (1 + w)) ∧ Inside (B H w) (H * (1 + w)) ∧
    Inside (C H w) (H * (1 + w)) ∧ Inside (D H w) (H * (1 + w)) ∧
    Sep (A H w) (B H w) ∧ Sep (A H w) (C H w) ∧ Sep (A H w) (D H w) ∧
    Sep (B H w) (C H w) ∧ Sep (B H w) (D H w) ∧ Sep (C H w) (D H w) := by
  have hd : 0 < 3 - w := by linarith
  have hwpos : 0 < w := by linarith
  have he : (3 - w) * q w = w * (1 - w) := by
    unfold q
    rw [mul_comm (3 - w), div_mul_cancel₀ _ hd.ne']
  have hq : 0 < q w := div_pos (mul_pos hwpos (by linarith)) hd
  have hqw : q w < w := by
    unfold q
    apply (div_lt_iff₀ hd).mpr
    linarith only [hwpos]
  obtain ⟨ha, hb, hc, hd'⟩ := sides (w := w) hH
  obtain ⟨ia, ib, ic, id'⟩ := containment hH hlo hhi he hq hqw (radius_sq hH hw hd.ne' he)
  exact ⟨ha, hb, hc, hd', ia, ib, ic, id', separation hpos hqw⟩

end TrianglePacking.Four
