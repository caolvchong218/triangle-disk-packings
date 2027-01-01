import TrianglePacking.FourArrow

/-! From projected vertices to a cyclic obstruction. The gap arguments
are counterclockwise gaps in degrees. Gaps above 170° need no projection
test in this relaxation. -/
noncomputable section
namespace TrianglePacking.FourLocal
open Real TrianglePacking.Cycle

variable {v w : Normal} {g r : ℝ} {s : Bool}

/-- The opposite secondary direction makes an offset g + 60°. Its sign is
irrelevant since we use only the minimum of the two endpoint reaches.
The final alternative covers the longer of the two secondary sides. -/
def Alternative (s : Bool) (v w : Normal) (g : ℝ) : Prop :=
  Principal s v w g ∨ Secondary s v w g ∨
  v.x / 2 + H * v.p + w.p * |sin (rad (g+60))| ≤ w.x * cos (rad (g+60)) ∨
  v.x / 2 + H * (1-v.p) ≤ w.x

def Arc (v w : Normal) (g : ℝ) : Prop :=
  0 ≤ g ∧ (g ≤ 170 → Alternative true v w g ∨ Alternative false w v g)

theorem Alternative.reduce (hv : Frame v) (hw : Frame w) (lg : 0 ≤ g)
    (rg : g ≤ 170) (hyp : Alternative s v w g) :
    Principal s v w g ∨ Secondary s v w g := by
  rcases hyp with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (wrong_secondary_impossible hv hw lg rg h).elim
  · linarith only [h, v.nonneg, H_bounds.1, w.upper,
      mul_le_mul_of_nonneg_left hv.half H_pos.le]

theorem Alternative.near (hv : Frame v) (hw : Frame w) (lg : 0 ≤ g)
    (rg : g < 120) (hyp : Alternative s v w g) :
    48 < g ∧ Arrow u s v w g := by
  rcases hyp.reduce hv hw lg (by linarith) with p | p
  · exact principalArrow hv hw lg rg p
  · exact secondaryArrow hv hw lg rg p

theorem Alternative.far (hv : Frame v) (hw : Frame w) (lg : 120 ≤ g)
    (rg : g ≤ 170) (hyp : Alternative s v w g) :
    Test u (!s) w v g := by
  rcases hyp.reduce hv hw (by linarith) rg with h | h
  · apply test_of_endpoint hv lg rg
    unfold Endpoint
    rw [show rad (180-g) = π-rad g by unfold rad; ring, sin_pi_sub,cos_pi_sub]
    linarith only [h.endpoint]
  · exact (secondary_large_impossible hv hw lg rg h).elim

theorem Arc.pair (h : Arc v w g) (hv : Frame v) (hw : Frame w) : Pair u v w g := by
  have close : g < 120 → 48 < g ∧ (Arrow u true v w g ∨ Arrow u false w v g) := by
    intro sm
    rcases h.2 (by linarith) with a | a
    · have t' := a.near hv hw h.1 sm
      exact ⟨t'.1,Or.inl t'.2⟩
    · have t' := a.near hw hv h.1 sm
      exact ⟨t'.1,Or.inr t'.2⟩
  refine ⟨?_,fun sm => (close sm).2,?_⟩
  · rcases lt_or_ge g 120 with sm | big
    · exact (close sm).1
    · linarith
  · intro lg rg
    rcases h.2 rg with a | a
    · exact Or.inr (a.far hv hw lg rg)
    · exact Or.inl (a.far hw hv lg rg)

/-- Necessary inequalities on one triangle. The normal records x < .115.
Greater depths are handled separately in the final radius theorem. -/
structure Bound (r : ℝ) (v : Normal) : Prop where
  half : v.p ≤ 1/2
  apex : (H+v.x)^2 + (1/2-v.p)^2 ≤ r^2

theorem Bound.frame (b : Bound r v) (small : r^2 < R₄^2) : Frame v :=
  ⟨b.half, b.apex.trans_lt small⟩

/-- Exterior alternative. The last four constraints are the two diagonals
read in both directions. -/
structure RingData (r : ℝ) where
  a : Normal
  b : Normal
  c : Normal
  d : Normal
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  ha : Bound r a
  hb : Bound r b
  hc : Bound r c
  hd : Bound r d
  total : α+β+γ+δ=360
  ab : Arc a b α
  bc : Arc b c β
  cd : Arc c d γ
  da : Arc d a δ
  ac : Arc a c (α+β)
  bd : Arc b d (β+γ)
  ca : Arc c a (γ+δ)
  db : Arc d b (δ+α)

theorem RingData.excluded (h : RingData r) (small : r^2 < R₄^2) : False := by
  have a := h.ha.frame small
  have b := h.hb.frame small
  have c := h.hc.frame small
  have d := h.hd.frame small
  exact noFourExterior (by linarith [u_bounds.1] : 3466/100000 < u)
    (a := h.a) (b := h.b) (c := h.c) (d := h.d)
    (α := h.α) (β := h.β) (γ := h.γ) (δ := h.δ)
    ⟨h.total, h.ab.pair a b, h.bc.pair b c, h.cd.pair c d, h.da.pair d a,
      h.ac.pair a c, h.bd.pair b d, h.ca.pair c a, h.db.pair d b⟩

end TrianglePacking.FourLocal
