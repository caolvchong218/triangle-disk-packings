import TrianglePacking.Separation

/-!
# Packings with an arbitrary disk center

Translation preserves all side lengths and all barycentric incidences.
For a nonempty family a disk of radius zero is impossible, so the radius
in the geometric predicate can be allowed to be nonnegative.
-/

noncomputable section
namespace TrianglePacking
open Set

/-- A packing in a closed disk with center c. The interiors here are
Mathlib's topological interiors in the real plane. -/
def PackingAt {n : ℕ} (T : Fin n → Tri) (c : Point) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, UnitTri (T i)) ∧
  (∀ i x, ClosedTri (T i) x → d2 x c ≤ r ^ 2) ∧
  ∀ i j, i ≠ j → Disjoint (interior {x | ClosedTri (T i) x})
    (interior {x | ClosedTri (T j) x})

private def shift (T : Tri) (v : Point) : Tri := ⟨T.a + v, T.b + v, T.c + v⟩

private theorem shift_unit {T : Tri} (ht : UnitTri T) (v : Point) : UnitTri (shift T v) := by
  simpa only [UnitTri, shift, d2, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using ht

private theorem shift_bary (T : Tri) (v : Point) {a b c : ℝ} (hs : a + b + c = 1) :
    bary (shift T v) a b c = bary T a b c + v := by
  apply Prod.ext
  · simp only [bary, shift, Prod.fst_add]
    linear_combination v.1 * hs
  · simp only [bary, shift, Prod.snd_add]
    linear_combination v.2 * hs

private theorem shift_closed {T : Tri} {x v : Point} (hx : ClosedTri (shift T v) x) :
    ClosedTri T (x - v) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx
  exact ⟨a, b, c, ha, hb, hc, hs, by rw [shift_bary T v hs, add_sub_cancel_right]⟩

private theorem shift_open {T : Tri} {x v : Point} (hx : OpenTri (shift T v) x) :
    OpenTri T (x - v) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx
  exact ⟨a, b, c, ha, hb, hc, hs, by rw [shift_bary T v hs, add_sub_cancel_right]⟩

private theorem shift_packing {n : ℕ} {T : Fin n → Tri} {c : Point} {r : ℝ}
    (hp : PackingAt T c r) (v : Point) :
    PackingAt (fun i => shift (T i) v) (c + v) r := by
  refine ⟨hp.1, fun i => shift_unit (hp.2.1 i) v, ?_, ?_⟩
  · intro i x hx
    rw [show d2 x (c + v) = d2 (x - v) c by
      simp only [d2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring]
    exact hp.2.2.1 i _ (shift_closed hx)
  · intro i j hne
    have hd := hp.2.2.2 i j hne
    rw [(hp.2.1 i).interior_eq, (hp.2.1 j).interior_eq] at hd
    rw [(shift_unit (hp.2.1 i) v).interior_eq, (shift_unit (hp.2.1 j) v).interior_eq]
    exact disjoint_left.mpr (fun _ hx hy => disjoint_left.mp hd (shift_open hx) (shift_open hy))

private theorem d2_le_zero {x c : Point} (h : d2 x c ≤ 0) : x = c := by
  unfold d2 at h
  apply Prod.ext
  · apply sub_eq_zero.mp
    nlinarith only [h, sq_nonneg (x.2 - c.2)]
  · apply sub_eq_zero.mp
    nlinarith only [h, sq_nonneg (x.1 - c.1)]

/-- A disk containing even one unit edge has positive radius. -/
theorem PackingAt.radius_pos {n : ℕ} {T : Fin n → Tri} {c : Point} {r : ℝ}
    (hp : PackingAt T c r) (hn : 0 < n) : 0 < r := by
  rcases lt_or_eq_of_le hp.1 with h | h
  · exact h
  subst r
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨ha, hb, _⟩ := closedTri_vertices (T i)
  have a : (T i).a = c := d2_le_zero (by simpa using hp.2.2.1 i _ ha)
  have b : (T i).b = c := d2_le_zero (by simpa using hp.2.2.1 i _ hb)
  have edge := (hp.2.1 i).1
  rw [a, b] at edge
  norm_num [d2] at edge

/-- At the origin the geometric and barycentric predicates agree. -/
theorem packingAt_origin_iff {n : ℕ} (hn : 0 < n) {T : Fin n → Tri} {r : ℝ} :
    PackingAt T 0 r ↔ Packing T r := by
  have norm_eq (x : Point) : d2 x 0 = dot x x := by simp [d2, dot, sq]
  constructor
  · intro hp
    refine ⟨hp.radius_pos hn, hp.2.1, ?_, ?_⟩
    · intro i x hx
      rw [← norm_eq]
      exact hp.2.2.1 i x hx
    · intro i j hne x hx hy
      have hd := hp.2.2.2 i j hne
      rw [(hp.2.1 i).interior_eq, (hp.2.1 j).interior_eq] at hd
      exact disjoint_left.mp hd hx hy
  · intro hp
    refine ⟨hp.1.le, hp.2.1, ?_, ?_⟩
    · intro i x hx
      rw [norm_eq]
      exact hp.2.2.1 i x hx
    · intro i j hne
      rw [(hp.2.1 i).interior_eq, (hp.2.1 j).interior_eq]
      exact disjoint_left.mpr (fun x hx hy => hp.2.2.2 i j hne x hx hy)

/-- Translating a nonempty packing to or from the origin preserves feasibility. -/
theorem exists_packingAt_iff {n : ℕ} (hn : 0 < n) (c : Point) (r : ℝ) :
    (∃ T : Fin n → Tri, PackingAt T c r) ↔ ∃ T : Fin n → Tri, Packing T r := by
  constructor
  · rintro ⟨T, hp⟩
    have ht := shift_packing hp (-c)
    rw [add_neg_cancel] at ht
    exact ⟨_, (packingAt_origin_iff hn).mp ht⟩
  · rintro ⟨T, hp⟩
    have ht := shift_packing ((packingAt_origin_iff hn).mpr hp) c
    rw [zero_add] at ht
    exact ⟨_, ht⟩

end TrianglePacking
