import TrianglePacking.RigidityThird
import TrianglePacking.ClosedThree
import TrianglePacking.RigidMotion

/-! # Uniqueness of the three-triangle optimum -/
namespace TrianglePacking
open Charts ThreeLower ThreeLower.Rigidity Real

private theorem change_azimuth {T : Tri} {a b x z d : ℝ}
    (h : Chart T (0+b+π) x z)
    (co : cos (b-a) = cos d) (si : sin (b-a) = sin d) :
    Chart T (0+a+π+d) x z := by
  apply h.replaceAngle
  have eq : normal d = normal (b-a) := Prod.ext co.symm si.symm
  rw [add_comm (0+a+π) d, shift eq, show b-a+(0+a+π) = 0+b+π by ring]

private theorem from_exception {T : Fin 3 → Tri} (p : Packing T R₃)
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a c b : Pose} (fa : Exterior (T i) 0 a) (fc : Exterior (T j) 0 c)
    (fb : Exterior (T k) 0 b) (ac : Limit a c (1/2)) : NormalThree T := by
  have ha := fa.fits (p.inside i)
  have hb := fb.fits (p.inside k)
  have hc := fc.fits (p.inside j)
  have ab := pair_choice ha hb (exterior_apart fa fb (p.sep ik))
  have bc := pair_choice hb hc (exterior_apart fb fc (p.sep jk.symm))
  obtain ⟨za,xb,s,hs,sc,zc,cb,sb,zb⟩ := third_fixed ha hb ac ab bc
  unfold Exterior at fa fb fc
  rw [ac.deep,za] at fa
  rw [ac.zero,neg_zero,zc] at fc
  rw [xb,neg_zero,zb] at fb
  refine ⟨i,j,k,0+a.u+π,s,ij,ik,jk,hs,fa,?_,?_⟩
  · apply change_azimuth fc
    · rw [ac.angle]
      rcases hs with rfl | rfl <;> simp [cos_pi_div_three]
    · rw [sc]
      rcases hs with rfl | rfl <;> simp [H]
  · rw [sub_eq_add_neg]
    have h : 2*π/3 = π-π/3 := by ring
    apply change_azimuth fb
    · rw [cb,h]
      rcases hs with rfl | rfl <;> simp [cos_pi_sub,cos_pi_div_three]
    · rw [sb,h]
      rcases hs with rfl | rfl <;> simp [sin_pi_sub,H]

theorem normalThree (T : Fin 3 → Tri) (p : Packing T R₃) : NormalThree T := by
  have center (i j k : Fin 3) (ci : Contains (T i)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      False := by
    obtain ⟨β,x,xc⟩ := ci
    have a := outside_of_other (T := T i) ⟨β,x,xc⟩ (p.sep ij) (p.2.1 j)
    have b := outside_of_other (T := T i) ⟨β,x,xc⟩ (p.sep ik) (p.2.1 k)
    obtain ⟨e,he,ie⟩ := along_center xc a (p.sep ij)
    obtain ⟨f,hf,hf'⟩ := along_center xc b (p.sep ik)
    exact closedCentral x e f (xc.fits (p.inside i)) (he.fits (p.inside j))
      (hf.fits (p.inside k)) ie hf' (exterior_apart he hf (p.sep jk))
  rcases classify (p.2.1 0) with ⟨a,fa⟩ | h
  case inr => exact (center 0 1 2 h (by decide) (by decide) (by decide)).elim
  rcases classify (p.2.1 1) with ⟨b,fb⟩ | h
  case inr => exact (center 1 0 2 h (by decide) (by decide) (by decide)).elim
  rcases classify (p.2.1 2) with ⟨c,fc⟩ | h
  case inr => exact (center 2 0 1 h (by decide) (by decide) (by decide)).elim
  have ha := fa.fits (p.inside 0)
  have hb := fb.fits (p.inside 1)
  have hc := fc.fits (p.inside 2)
  rcases pair_choice ha hb (exterior_apart fa fb (p.sep (by decide))) with ab | h | h
  · rcases pair_choice hb hc (exterior_apart fb fc (p.sep (by decide))) with bc | h | h
    · rcases pair_choice hc ha (exterior_apart fc fa (p.sep (by decide))) with ca | h | h
      · exact (impossible ab bc ca).elim
      · exact from_exception p (by decide) (by decide) (by decide) fc fa fb h
      · exact from_exception p (by decide) (by decide) (by decide) fa fc fb h
    · exact from_exception p (by decide) (by decide) (by decide) fb fc fa h
    · exact from_exception p (by decide) (by decide) (by decide) fc fb fa h
  · exact from_exception p (by decide) (by decide) (by decide) fa fb fc h
  · exact from_exception p (by decide) (by decide) (by decide) fb fa fc h

/-- Any two optimal packings of three triangles agree under a single
Euclidean isometry of the whole plane and a relabeling of the triangles. -/
theorem uniqueThree {T U : Fin 3 → Tri} {c d : Point}
    (ht : PackingAt T c R₃) (hu : PackingAt U d R₃) :
    ∃ (g : Point ≃ Point) (σ : Equiv.Perm (Fin 3)), g c = d ∧
      (∀ x y : Point, d2 (g x) (g y) = d2 x y) ∧
      ∀ i x, ClosedTri (T i) x ↔ ClosedTri (U (σ i)) (g x) :=
  rigid_of_normal normalThree ht hu

end TrianglePacking
