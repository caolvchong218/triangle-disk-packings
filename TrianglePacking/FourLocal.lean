import TrianglePacking.Angles
import TrianglePacking.Cycle
import TrianglePacking.WitnessFour

/-!
# Normal-frame estimates for four triangles

The geometric inputs below are inequalities in an already chosen normal
frame. We use the squared apex bound directly, in place of differentiating
the function g. Angles passed to the cyclic lemmas are in degrees.
-/

noncomputable section
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

def q := Four.q w₄
def u := H * q
def t := H * w₄
def pStar := w₄ - q / 2

theorem w_bounds : 0.13229695 < w₄ ∧ w₄ < 0.13229696 := by
  have h : 0.13229695665526 < w₄ ∧ w₄ < 0.13229695665528 ∧ quartic w₄ = 0 :=
    Classical.choose_spec root₄_exists
  constructor <;> linarith only [h.1, h.2.1]

theorem q_eq : (3 - w₄) * q = w₄ * (1 - w₄) := by
  unfold q Four.q
  rw [mul_comm (3 - w₄), div_mul_cancel₀ _ (by linarith [w_bounds.2] : 3 - w₄ ≠ 0)]

theorem q_bounds : 0.040025 < q ∧ q < 0.04004 := by
  obtain ⟨l, r⟩ := w_bounds
  unfold q Four.q
  have den : 0 < 3 - w₄ := by linarith
  constructor
  · apply (lt_div_iff₀ den).mpr
    linarith only [l, mul_nonneg (sub_nonneg.mpr r.le)
      (show 0 ≤ 0.13229696 + w₄ by linarith)]
  · apply (div_lt_iff₀ den).mpr
    linarith only [r, mul_nonneg (sub_nonneg.mpr l.le)
      (show 0 ≤ w₄ + 0.13229695 by linarith)]

theorem u_bounds : 0.03466 < u ∧ u < 0.03468 := by
  unfold u
  constructor
  · linarith only [mul_le_mul H_bounds.1.le q_bounds.1.le (by norm_num) H_pos.le]
  · linarith only [mul_le_mul H_bounds.2.le q_bounds.2.le
      (by linarith [q_bounds.1] : 0 ≤ q) (by norm_num)]

theorem t_bounds : 0.11457 < t ∧ t < 0.11458 := by
  unfold t
  constructor
  · linarith only [mul_le_mul H_bounds.1.le w_bounds.1.le (by norm_num) H_pos.le]
  · linarith only [mul_le_mul H_bounds.2.le w_bounds.2.le
      (by linarith [w_bounds.1] : 0 ≤ w₄) (by norm_num)]

theorem pStar_bounds : 0.11226 < pStar ∧ pStar < 0.11230 := by
  unfold pStar
  constructor <;> linarith only [q_bounds.1, q_bounds.2, w_bounds.1, w_bounds.2]

theorem t_eq : t = u / 2 + H * pStar := by unfold t u pStar; ring

theorem radius0 : R₄ ^ 2 = H ^ 2 + (1 / 2 - q) ^ 2 := by
  have hd : 3 - w₄ ≠ 0 := by linarith [w_bounds.2]
  have hw := w₄_spec.2.2
  unfold quartic at hw
  unfold R₄
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination (3 - w₄)^2 * ((1 + w₄)^2 - 1) * H_sq - hw / 4 +
    (3 - w₄ - (3 - w₄) * q - w₄ * (1 - w₄)) * q_eq

theorem radiusU : R₄ ^ 2 = (H + u) ^ 2 + (1 / 2 - pStar) ^ 2 := by
  rw [radius0]
  unfold u pStar
  linear_combination -(2 * q + q^2) * H_sq - q_eq

/-- A framed exterior triangle whose apex is strictly inside the disk. -/
structure Frame (v : Normal) : Prop where
  half : v.p ≤ 1 / 2
  apex : (H + v.x)^2 + (1 / 2 - v.p)^2 < R₄^2

variable {v w : Normal} {g : ℝ} {s : Bool}

/-- A supporting-line inequality for the circular arc at an arbitrary point.
The hypothesis on X permits the same lemma to be used for a central side. -/
theorem tangent {X P a b : ℝ}
    (apex : (H + X)^2 + (1 / 2 - P)^2 < R₄^2)
    (base : R₄^2 = (H + a)^2 + (1 / 2 - b)^2) :
    (H + a) * (X - a) < (1 / 2 - b) * (P - b) := by
  linarith only [apex, base, sq_nonneg (X - a), sq_nonneg (P - b)]

theorem Frame.depth (h : Frame v) : v.x < t := by
  have hs : R₄ = H + t := by unfold R₄ t; ring
  have ha := h.apex
  rw [hs] at ha
  by_contra! bad
  linarith only [ha, sq_nonneg (1 / 2 - v.p),
    mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ 2 * H + v.x + t by linarith [H_pos, v.nonneg, t_bounds.1])]

theorem Frame.linear (h : Frame v) : q + 1.88 * v.x < v.p := by
  have edge : H * v.x < (1 / 2 - q) * (v.p - q) := by
    simpa using tangent (a := 0) (b := q) h.apex (by simpa using radius0)
  by_contra! bad
  linarith only [edge, mul_le_mul_of_nonneg_left bad
      (show 0 ≤ 1 / 2 - q by linarith [q_bounds.2]),
    mul_nonneg (show 0 ≤ H - 1.88 * (1 / 2 - q) by linarith [q_bounds.1, H_bounds.1])
      v.nonneg]

theorem Frame.rise (h : Frame v) : u + 1.12 * v.x < H * v.p - v.x / 2 := by
  unfold u
  linarith only [mul_lt_mul_of_pos_left h.linear H_pos,
    mul_le_mul_of_nonneg_right H_bounds.1.le v.nonneg, v.nonneg]

theorem Frame.aboveU (h : Frame v) (hi : u ≤ v.x) :
    pStar + 1.8 * (v.x - u) < v.p := by
  have edge := tangent h.apex radiusU
  by_contra! bad
  linarith only [edge, mul_le_mul_of_nonneg_left bad
      (show 0 ≤ 1 / 2 - pStar by linarith [pStar_bounds.2]),
    mul_nonneg (show 0 ≤ H + u - 1.8 * (1 / 2 - pStar) by
      linarith [H_bounds.1, u_bounds.1, pStar_bounds.1]) (sub_nonneg.mpr hi)]

/-- The tangent at zero in the opposite direction, for the side of the
center-containing triangle with support B. -/
theorem interiorTangent {A B P : ℝ} (hb : 0 ≤ B)
    (apex : (H - B)^2 + (1 / 2 - P)^2 < R₄^2)
    (support : -B / 2 + H * P ≤ A) : u - 2.14 * B ≤ A := by
  have edge : H * (-B) < (1 / 2 - q) * (P - q) := by
    simpa using tangent (X := -B) (a := 0) (b := q)
      (by simpa [sub_eq_add_neg] using apex) (by simpa using radius0)
  have hp : q - 1.89 * B < P := by
    by_contra! bad
    linarith only [edge, mul_le_mul_of_nonneg_left bad
        (show 0 ≤ 1 / 2 - q by linarith [q_bounds.2]),
      mul_nonneg (show 0 ≤ 1.89 * (1 / 2 - q) - H by
        linarith [H_bounds.2, q_bounds.2]) hb]
  unfold u
  linarith only [support, mul_lt_mul_of_pos_left hp H_pos,
    mul_le_mul_of_nonneg_right H_bounds.2.le hb, hb]



def rad (d : ℝ) := d * π / 180

theorem rad_mono : StrictMono rad := by
  intro a b hab
  unfold rad
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab pi_pos) (by norm_num)

theorem rad_zero : rad 0 = 0 := by unfold rad; ring
theorem rad_sixty : rad 60 = π / 3 := by unfold rad; ring
theorem rad_ninety : rad 90 = π / 2 := by unfold rad; ring

private theorem sinLower {x l r z : ℝ} (lo : l ≤ x) (hi : x ≤ r)
    (pos : 0 < l) (est : z ≤ l - r^3 / 6) : z < sin x := by
  have hx := pos.trans_le lo
  linarith only [lo, est, sin_gt_sub_cube hx, pow_le_pow_left₀ hx.le hi 3]

theorem sin10 : 0.17 < sin (rad 10) := by
  apply sinLower (l := 0.1745) (r := 0.1746)
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

theorem sin40 : 0.64 < sin (rad 40) := by
  apply sinLower (l := 0.6981) (r := 0.6982)
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

theorem sin2 : 0.034 < sin (rad 2) := by
  apply sinLower (l := 0.0349) (r := 0.035)
  all_goals try unfold rad
  all_goals linarith only [pi_gt_d4, pi_lt_d4]

theorem sin_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 90) (hab : a ≤ b) :
    sin (rad a) ≤ sin (rad b) := by
  have lo := rad_mono.monotone ha
  have hi := rad_mono.monotone hb
  rw [rad_zero] at lo
  rw [rad_ninety] at hi
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hi (rad_mono.monotone hab)

/-- The length from the perpendicular foot in the chosen tangent direction. -/
def reach (v : Normal) (s : Bool) : ℝ :=
  if v.ccw = s then 1 - v.p else v.p

theorem Frame.reach_ge (h : Frame v) (s : Bool) : v.p ≤ reach v s := by
  unfold reach
  split <;> linarith only [h.half]

theorem reach_long (l : Long v s) : 0.835 < reach v s := by
  rw [reach, if_pos l.1]
  linarith only [l.2]

/-- Testing a target endpoint against the owner's principal side. The
test direction is 180° minus the gap, turned toward the chosen tangent. -/
def Endpoint (s : Bool) (owner target : Normal) (g : ℝ) : Prop :=
  reach target s * sin (rad (180 - g)) - target.x * cos (rad (180 - g)) ≤ owner.x

private theorem Endpoint.longBound {k : ℝ} (test : Endpoint s w v g)
    (l : Long v s) (kpos : 0 ≤ k) (ks : k ≤ sin (rad (180 - g))) :
    0.835 * k ≤ w.x + v.x := by
  unfold Endpoint at test
  linarith only [test, mul_le_mul (reach_long l).le ks kpos
      (show 0 ≤ reach v s by linarith [reach_long l]),
    mul_le_mul_of_nonneg_left (cos_le_one (rad (180 - g))) v.nonneg]

private theorem Endpoint.high (test : Endpoint s w v g) (h : Frame v)
    (lg : 120 ≤ g) (rg : g ≤ 140) (hi : u ≤ v.x) : u < w.x := by
  have hs := sin40.trans_le (sin_interval (by norm_num) (by linarith) (by linarith) :
    sin (rad 40) ≤ sin (rad (180 - g)))
  have hc : cos (rad (180 - g)) ≤ 0.77 := by
    by_contra! bad
    linarith only [sin_sq_add_cos_sq (rad (180 - g)),
      pow_le_pow_left₀ (by norm_num) bad.le 2, pow_le_pow_left₀ (by norm_num) hs.le 2]
  have hp := (h.aboveU hi).trans_le (h.reach_ge s)
  have pos : 0 ≤ reach v s := by linarith only [hp, hi, pStar_bounds.1]
  unfold Endpoint at test
  linarith only [test, mul_le_mul hp.le hs.le (by norm_num) pos,
    mul_le_mul_of_nonneg_left hc v.nonneg, pStar_bounds.1, u_bounds.2, hi]

private theorem Endpoint.angular (test : Endpoint s w v g) (h : Frame v)
    (lg : 120 ≤ g) (rg : g ≤ 170) (low : v.x < u) :
    u + 1.12 * v.x - 0.003 * (g - 120) ≤ w.x := by
  let z := q + 1.88 * v.x
  have hz : 0 ≤ z := by unfold z; linarith only [q_bounds.1, v.nonneg]
  have upper : z + v.x ≤ 0.15 := by unfold z; linarith only [q_bounds.2, low, u_bounds.2]
  have hz' : z ≤ reach v s := h.linear.le.trans (h.reach_ge s)
  have base : u + 1.12 * v.x ≤ H * z - v.x / 2 := by
    unfold u z
    linarith only [mul_le_mul_of_nonneg_right H_bounds.1.le v.nonneg, v.nonneg]
  let d := rad (180 - g)
  have ds : 0 ≤ sin d := by
    have lower := sin_interval (a := 0) (b := 180 - g) (by norm_num) (by linarith) (by linarith)
    rw [rad_zero, sin_zero] at lower
    exact lower
  have dl : d ≤ π / 3 := by
    rw [← rad_sixty]
    exact rad_mono.monotone (by linarith)
  have dd : |π / 3 - d| ≤ 0.02 * (g - 120) := by
    rw [abs_of_nonneg (sub_nonneg.mpr dl)]
    unfold d rad
    linarith only [mul_nonneg (show 0 ≤ 3.6 - π by linarith [pi_lt_d2]) (sub_nonneg.mpr lg)]
  have hs := (le_abs_self _).trans ((abs_sin_sub_sin_le (π / 3) d).trans dd)
  have hc := (neg_le_abs _).trans ((abs_cos_sub_cos_le (π / 3) d).trans dd)
  rw [sin60] at hs
  rw [cos_pi_div_three] at hc
  change reach v s * sin d - v.x * cos d ≤ w.x at test
  linarith only [base, test, mul_le_mul_of_nonneg_right hz' ds,
    mul_le_mul_of_nonneg_left hs hz, mul_le_mul_of_nonneg_left hc v.nonneg,
    mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr lg)]

/-- All five large-gap constraints follow from the apex and endpoint tests.
The input includes no trigonometric estimates. -/
theorem test_of_endpoint (h : Frame v) (lg : 120 ≤ g) (rg : g ≤ 170)
    (test : Endpoint s w v g) : Test u s w v g := by
  constructor
  · intro eq
    unfold Endpoint at test
    rw [eq, show (180:ℝ) - 120 = 60 by norm_num, rad_sixty, sin60, cos_pi_div_three] at test
    linarith only [test, h.rise, v.nonneg, mul_le_mul_of_nonneg_right (h.reach_ge s) H_pos.le]
  · intro l
    have hs := sin10.trans_le (sin_interval (by norm_num) (by linarith) (by linarith) :
      sin (rad 10) ≤ sin (rad (180 - g)))
    linarith only [test.longBound l (by norm_num) hs.le]
  · intro mid l
    have hs := sin40.trans_le (sin_interval (by norm_num) (by linarith) (by linarith) :
      sin (rad 40) ≤ sin (rad (180 - g)))
    linarith only [test.longBound l (by norm_num) hs.le]
  · exact fun mid => test.high h lg mid
  · intro _ low
    linarith only [test.angular h lg rg low]

