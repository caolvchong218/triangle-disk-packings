import TrianglePacking.Results

/-!
# Keeping triangle labels while translating a packing

The existential translation theorem is insufficient for comparing two
specified packings. Here each triangle keeps its original index.
-/

noncomputable section
namespace TrianglePacking.Rigid
open Set

def centered (T : Tri) (c : Point) : Tri := ⟨T.a - c, T.b - c, T.c - c⟩

private theorem translated_d2 (x y c : Point) : d2 (x - c) (y - c) = d2 x y := by
  simp only [d2, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem centered_bary (T : Tri) (c : Point) {a b d : ℝ} (hs : a + b + d = 1) :
    bary (centered T c) a b d = bary T a b d - c := by
  apply Prod.ext
  · simp only [bary, centered, Prod.fst_sub]
    linear_combination -c.1 * hs
  · simp only [bary, centered, Prod.snd_sub]
    linear_combination -c.2 * hs

theorem centered_closed (T : Tri) (c x : Point) :
    ClosedTri (centered T c) (x - c) ↔ ClosedTri T x := by
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hs, he⟩
    rw [centered_bary T c hs] at he
    exact ⟨a, b, d, ha, hb, hd, hs, by simpa using congrArg (· + c) he⟩
  · rintro ⟨a, b, d, ha, hb, hd, hs, rfl⟩
    exact ⟨a, b, d, ha, hb, hd, hs, (centered_bary T c hs).symm⟩

private theorem restore_open {T : Tri} {c x : Point} (hx : OpenTri (centered T c) x) :
    OpenTri T (x + c) := by
  obtain ⟨a, b, d, ha, hb, hd, hs, rfl⟩ := hx
  exact ⟨a, b, d, ha, hb, hd, hs, by rw [centered_bary T c hs, sub_add_cancel]⟩

theorem centered_packing_of_pos {n : ℕ} (hn : 0 < n) {T : Fin n → Tri} {c : Point} {r : ℝ}
    (hp : PackingAt T c r) :
    Packing (fun i => centered (T i) c) r := by
  refine ⟨hp.radius_pos hn, ?_, ?_, ?_⟩
  · intro i
    simpa only [UnitTri, centered, translated_d2] using hp.2.1 i
  · intro i x hx
    have h : ClosedTri (T i) (x + c) :=
      (centered_closed (T i) c (x + c)).mp (by simpa only [add_sub_cancel_right] using hx)
    rw [show dot x x = d2 (x + c) c by
      simp only [d2, dot, Prod.fst_add, Prod.snd_add]; ring]
    exact hp.2.2.1 i _ h
  · intro i j hne x hx hy
    have hd := hp.2.2.2 i j hne
    rw [(hp.2.1 i).interior_eq, (hp.2.1 j).interior_eq] at hd
    exact disjoint_left.mp hd (restore_open hx) (restore_open hy)

theorem centered_packing {T : Fin 3 → Tri} {c : Point} {r : ℝ} (hp : PackingAt T c r) :
    Packing (fun i => centered (T i) c) r := centered_packing_of_pos (by decide) hp

/-- Shift to the origin, apply a bijection there, then restore the second center. -/
def moveCenters (c d : Point) (g : Point ≃ Point) : Point ≃ Point where
  toFun x := g (x - c) + d
  invFun y := g.symm (y - d) + c
  left_inv x := by simp
  right_inv y := by simp

theorem moveCenters_d2 (c d : Point) (g : Point ≃ Point)
    (hg : ∀ x y : Point, d2 (g x) (g y) = d2 x y) (x y : Point) :
    d2 (moveCenters c d g x) (moveCenters c d g y) = d2 x y := by
  rw [← translated_d2 (moveCenters c d g x) (moveCenters c d g y) d]
  change d2 (g (x - c) + d - d) (g (y - c) + d - d) = _
  rw [add_sub_cancel_right, add_sub_cancel_right, hg, translated_d2]

theorem moveCenters_closed {T U : Tri} {c d : Point} {g : Point ≃ Point}
    (h : ∀ z, ClosedTri (centered T c) z ↔ ClosedTri (centered U d) (g z)) (x : Point) :
    ClosedTri T x ↔ ClosedTri U (moveCenters c d g x) := by
  rw [← centered_closed T c x, ← centered_closed U d (moveCenters c d g x)]
  change ClosedTri (centered T c) (x - c) ↔ ClosedTri (centered U d) (g (x - c) + d - d)
  rw [add_sub_cancel_right]
  exact h _

end TrianglePacking.Rigid
