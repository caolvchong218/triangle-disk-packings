import Mathlib.Data.Real.Basic

/-!
# Ordering three or four objects while retaining geometric constraints

Insert one object into a sorted tuple. When ordering the shorter tuple,
its unary predicate also records the relation with the object still to
be inserted. Ties in the key are allowed.
-/

namespace TrianglePacking

private theorem insertThird {X : Type*} (key : X → ℝ) (P : X → X → Prop)
    (Q : X → Prop) (symm : ∀ {x y : X}, P x y → P y x) {a b c : X}
    (h : key a ≤ key b) (ha : Q a) (hb : Q b) (hc : Q c)
    (ab : P a b) (ac : P a c) (bc : P b c) :
    ∃ a b c, key a ≤ key b ∧ key b ≤ key c ∧ Q a ∧ Q b ∧ Q c ∧
      P a b ∧ P a c ∧ P b c := by
  rcases le_total (key c) (key a) with hca | hac
  · exact ⟨c, a, b, hca, h, hc, ha, hb, symm ac, symm bc, ab⟩
  rcases le_total (key c) (key b) with hcb | hbc
  · exact ⟨a, c, b, hac, hcb, ha, hc, hb, ac, ab, symm bc⟩
  · exact ⟨a, b, c, h, hbc, ha, hb, hc, ab, ac, bc⟩

/-- Three objects in nondecreasing order, retaining all pairwise relations. -/
theorem orderThree {X : Type*} (key : X → ℝ) (P : X → X → Prop)
    (Q : X → Prop) (symm : ∀ {x y : X}, P x y → P y x) {a b c : X}
    (ha : Q a) (hb : Q b) (hc : Q c) (ab : P a b) (ac : P a c) (bc : P b c) :
    ∃ a b c, key a ≤ key b ∧ key b ≤ key c ∧ Q a ∧ Q b ∧ Q c ∧
      P a b ∧ P a c ∧ P b c := by
  rcases le_total (key a) (key b) with h | h
  · exact insertThird key P Q symm h ha hb hc ab ac bc
  · exact insertThird key P Q symm h hb ha hc (symm ab) bc ac

/-- Four objects in nondecreasing order, retaining all six pairwise relations. -/
theorem orderFour {X : Type*} (key : X → ℝ) (P : X → X → Prop)
    (Q : X → Prop) (symm : ∀ {x y : X}, P x y → P y x) {a b c d : X}
    (ha : Q a) (hb : Q b) (hc : Q c) (hd : Q d)
    (ab : P a b) (ac : P a c) (ad : P a d) (bc : P b c) (bd : P b d) (cd : P c d) :
    ∃ a b c d, key a ≤ key b ∧ key b ≤ key c ∧ key c ≤ key d ∧
      Q a ∧ Q b ∧ Q c ∧ Q d ∧ P a b ∧ P a c ∧ P a d ∧ P b c ∧ P b d ∧ P c d := by
  obtain ⟨e, f, g, hef, hfg, ⟨he, ed⟩, ⟨hf, fd⟩, ⟨hg, gd⟩, ef, eg, fg⟩ :=
    orderThree key P (fun x => Q x ∧ P x d) symm (a := a) (b := b) (c := c)
      ⟨ha, ad⟩ ⟨hb, bd⟩ ⟨hc, cd⟩ ab ac bc
  rcases le_total (key d) (key e) with hde | hed
  · exact ⟨d, e, f, g, hde, hef, hfg, hd, he, hf, hg, symm ed, symm fd, symm gd, ef, eg, fg⟩
  rcases le_total (key d) (key f) with hdf | hfd
  · exact ⟨e, d, f, g, hed, hdf, hfg, he, hd, hf, hg, ed, ef, eg, symm fd, symm gd, fg⟩
  rcases le_total (key d) (key g) with hdg | hgd
  · exact ⟨e, f, d, g, hef, hfd, hdg, he, hf, hd, hg, ef, ed, eg, fd, fg, symm gd⟩
  · exact ⟨e, f, g, d, hef, hfg, hgd, he, hf, hg, hd, ef, eg, ed, fg, fd, gd⟩

end TrianglePacking
