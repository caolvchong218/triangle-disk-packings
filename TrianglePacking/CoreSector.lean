import TrianglePacking.Charts

/-! Conversion of a Cartesian central chart into the three vertex
projections and the three opposite-corner bounds of the sector argument. -/

noncomputable section
namespace TrianglePacking.Charts
open Real ThreeLower

private theorem cos120 : cos (2*π/3) = -(1/2) := by
  rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]

private theorem sin120 : sin (2*π/3) = H := by
  rw [show 2*π/3 = π-π/3 by ring, sin_pi_sub, sin60]

private theorem cos240 : cos (4*π/3) = -(1/2) := by
  rw [show 4*π/3 = π/3+π by ring, cos_add_pi, cos_pi_div_three]

private theorem sin240 : sin (4*π/3) = -H := by
  rw [show 4*π/3 = π/3+π by ring, sin_add_pi, sin60]

/-- Each sector uses the projection of the vertex shared by the two
bounding sides. The formulas apply also on the bounding rays. -/
theorem Central.sector {T : Tri} {β z k : ℝ} {i : Core} (f : Central T β i)
    (lo : -(2*π/3) ≤ z) (hi : z ≤ 4*π/3)
    (h : AllV T (fun p => dot (normal (β+z)) p ≤ k)) : Sector i.a i.b i.c z k := by
  obtain ⟨d,chart,hb,hc⟩ := f
  have ht := (chart.test (β+z) (· ≤ k)).mp h
  simp only [add_sub_cancel_left] at ht
  refine ⟨lo,hi,?_,?_,?_⟩
  · intro _
    rw [hc, sin_add, sin120, cos120, sin_neg]
    unfold minus
    linarith only [mul_le_mul_of_nonneg_left ht.2.1 H_pos.le]
  · intro _ _
    rw [hb, sin_sub, sin120, cos120]
    unfold plus
    linarith only [mul_le_mul_of_nonneg_left ht.1 H_pos.le]
  · intro _
    rw [hb, hc, sin_sub, sin_sub, sin240, cos240, sin120, cos120]
    unfold plus minus
    linarith only [mul_le_mul_of_nonneg_left ht.2.2 H_pos.le]

private theorem positive_piece {a b x y k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : x+y = 2*π/3)
    (h : a*sin x + b*sin y ≤ H*k) : 0 < k := by
  have lx : x < π := by linarith only [hy,sum,pi_pos]
  have ly : y < π := by linarith only [hx,sum,pi_pos]
  have pos : 0 < a*sin x + b*sin y := by
    rcases lt_or_eq_of_le hx with xp | x0
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (sin_pos_of_pos_of_lt_pi xp lx))
        (mul_nonneg hb.le (sin_nonneg_of_nonneg_of_le_pi hy ly.le))
    · have yp : 0 < y := by linarith only [sum,x0,pi_pos]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sin_nonneg_of_nonneg_of_le_pi hx lx.le))
        (mul_pos hb (sin_pos_of_pos_of_lt_pi yp ly))
  exact pos_of_mul_pos_right (pos.trans_le h) H_pos.le

/-- Every permitted central support is strictly positive, including at
the two descriptions of the third side normal. -/
theorem sector_pos {i : Core} {z k : ℝ} (hz : Sector i.a i.b i.c z k) : 0 < k := by
  have hc := i.ha.trans_le i.ac
  rcases le_total z 0 with left | nonneg
  · refine positive_piece i.ha hc ?_ ?_ ?_ (hz.left left)
    · linarith only [hz.lo]
    · linarith only [left]
    · ring
  rcases le_total z (2*π/3) with mid | right
  · refine positive_piece i.ha i.hb ?_ nonneg ?_ (hz.middle nonneg mid)
    · linarith only [mid]
    · ring
  · refine positive_piece i.hb hc ?_ ?_ ?_ (hz.right right)
    · linarith only [hz.hi]
    · linarith only [right]
    · ring

private theorem corner {A B d r : ℝ} (h : (A-H)^2+d^2 ≤ r^2)
    (side : B = plus A d ∨ B = minus A d) :
    (H-A)^2+(1/2-(B+A/2)/H)^2 ≤ r^2 := by
  rcases side with pos | neg
  · have hdiv : (B+A/2)/H = 1/2+d := by
      apply (div_eq_iff H_pos.ne').mpr
      rw [pos]; unfold plus; ring
    rw [hdiv]
    linarith only [h]
  · have hdiv : (B+A/2)/H = 1/2-d := by
      apply (div_eq_iff H_pos.ne').mpr
      rw [neg]; unfold minus; ring
    rw [hdiv]
    linarith only [h]

private theorem rotated_apex {U : Tri} {θ A d r : ℝ} (h : Inside U r)
    (f : SideFrame ⟨U.b,U.c,U.a⟩ θ A d ∨ SideFrame ⟨U.c,U.a,U.b⟩ θ A d) :
    (A-H)^2+d^2 ≤ r^2 := by
  rcases f with left | right
  · exact ((left.inside_iff r).mp ((same.rot U _).mp h)).2.2
  · exact ((right.inside_iff r).mp ((same.rev U _).mp h)).2.2

/-- The apex inequality in each of the three cyclic frames gives the
corresponding opposite-corner inequality. -/
theorem Central.fits {T : Tri} {β r : ℝ} {i : Core} (f : Central T β i)
    (h : Inside T r) : i.Fits r := by
  obtain ⟨d,chart,hb,hc⟩ := f
  have ha := (chart.bounds h).2.2
  obtain ⟨U,s,_,g⟩ := chart
  have hu : Inside U r := (s _).mp h
  have bp : (i.b-H)^2+(zp i.a d)^2 ≤ r^2 := by
    rw [hb]; exact rotated_apex hu g.rotatePlus
  have cm : (i.c-H)^2+(zm i.a d)^2 ≤ r^2 := by
    rw [hc]; exact rotated_apex hu g.rotateMinus
  refine ⟨corner bp (Or.inr ?_), corner ha (Or.inl hb), corner cm (Or.inl ?_)⟩
  · rw [hb]; exact (turnP i.a d).2.symm
  · rw [hc]; exact (turnM i.a d).1.symm

end TrianglePacking.Charts
