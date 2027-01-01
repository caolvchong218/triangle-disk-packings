import TrianglePacking.Charts
import TrianglePacking.Axis

/-! Choose the distinguished side. Transport a separating axis along both
cyclic relabelings. -/
noncomputable section
namespace TrianglePacking.Charts
open Real ThreeLower

variable {T U V : Tri} {φ A z r θ B w : ℝ}

theorem Chart.turnPlus (f : Chart T φ A z) :
    Chart T (φ+2*π/3) (plus A z) (zp A z) := by
  obtain ⟨V,s,t,k⟩ := f
  rcases k.rotatePlus with h | h
  · exact ⟨_,s.trans (same.rot V),⟨t.2.1,t.2.2,t.1⟩,h⟩
  · exact ⟨_,s.trans (same.rev V),⟨t.2.2,t.1,t.2.1⟩,h⟩

theorem Chart.turnMinus (f : Chart T φ A z) :
    Chart T (φ-2*π/3) (minus A z) (zm A z) := by
  obtain ⟨V,s,t,k⟩ := f
  rcases k.rotateMinus with h | h
  · exact ⟨_,s.trans (same.rot V),⟨t.2.1,t.2.2,t.1⟩,h⟩
  · exact ⟨_,s.trans (same.rev V),⟨t.2.2,t.1,t.2.1⟩,h⟩

def Outside (T : Tri) := ∃ e : Pose, Exterior T 0 e
def Contains (T : Tri) := ∃ β : ℝ, ∃ i : Core, Central T β i

theorem Chart.outside (f : Chart T φ A z) (ha : A ≤ 0) : Outside T := by
  refine ⟨⟨φ-π,-A,z,neg_nonneg.mpr ha⟩,?_⟩
  change Chart T (0+(φ-π)+π) (- -A) z
  simpa only [zero_add,sub_add_cancel,neg_neg] using f

theorem Chart.inside (f : Chart T φ A z) (ha : 0 < A) (hb : 0 < plus A z)
    (ac : A ≤ minus A z) (bc : plus A z ≤ minus A z) : Contains T :=
  ⟨φ,⟨A,plus A z,minus A z,ha,hb,ac,bc,supportSum A z⟩,z,f,rfl,rfl⟩

theorem classify (h : UnitTri T) : Outside T ∨ Contains T := by
  obtain ⟨φ,a,s,k⟩ := h.sideFrame
  have f : Chart T φ a s := ⟨T,same.refl T,h,k⟩
  rcases le_or_gt a 0 with ha | ha
  · exact Or.inl (f.outside ha)
  rcases le_or_gt (plus a s) 0 with hb | hb
  · exact Or.inl (f.turnPlus.outside hb)
  rcases le_or_gt (minus a s) 0 with hc | hc
  · exact Or.inl (f.turnMinus.outside hc)
  right
  rcases le_total (plus a s) (minus a s) with bc | cb
  · rcases le_total a (minus a s) with ac | ca
    · exact f.inside ha hb ac bc
    · apply f.turnPlus.inside hb
      · rwa [(turnP a s).1]
      · rw [(turnP a s).2]; exact bc.trans ca
      · rwa [(turnP a s).1,(turnP a s).2]
  · rcases le_total a (plus a s) with ab | ba
    · apply f.turnMinus.inside hc
      · rwa [(turnM a s).1]
      · rwa [(turnM a s).2]
      · rwa [(turnM a s).1,(turnM a s).2]
    · apply f.turnPlus.inside hb
      · rwa [(turnP a s).1]
      · rwa [(turnP a s).2]
      · rw [(turnP a s).1,(turnP a s).2]; exact cb.trans ba

def Beyond (U : Tri) (φ A : ℝ) := AllV U (fun p => A ≤ dot (normal φ) p)

def AxisChoice (U : Tri) (φ A z : ℝ) : Prop :=
  Beyond U φ A ∨ Beyond U (φ+2*π/3) (plus A z) ∨ Beyond U (φ-2*π/3) (minus A z)

private theorem ofScale {m : Point} {k l : ℝ} (hl : 0 < l)
    (h : AllV V (fun p => k ≤ dot m p)) (s : same U V)
    (eq : k = l*A ∧ ∀ p, dot m p = l*dot (normal φ) p) : Beyond U φ A := by
  apply (s _).mpr
  simp only [AllV,eq.1,eq.2,mul_le_mul_iff_right₀ hl] at h
  exact h

private theorem edgeChoice (f : SideFrame T φ A z) (s : same U V) (e : EdgeSep T V) :
    AxisChoice U φ A z := by
  obtain ⟨m,k,hm,ht,hv,he⟩ := e
  obtain ⟨l,hl,h|h|h⟩ := f.orient_any hm ht he
  · exact Or.inl (ofScale hl hv s h)
  · exact Or.inr (Or.inl (ofScale hl hv s h))
  · exact Or.inr (Or.inr (ofScale hl hv s h))

theorem chart_separate (f : Chart T φ A z) (g : Chart U θ B w) (h : Sep T U) :
    AxisChoice U φ A z ∨ AxisChoice T θ B w := by
  obtain ⟨T',st,ht,ft⟩ := f
  obtain ⟨U',su,_,fu⟩ := g
  obtain ⟨m,hm,k,kt,ku⟩ := h
  have sep : Sep T' U' := ⟨m,hm,k,(st _).mp kt,(su _).mp ku⟩
  exact (sep.edgeSep ht).imp (edgeChoice ft su) (edgeChoice fu st)

theorem reverseSep (h : Sep T U) : Sep U T := by
  obtain ⟨m,hm,k,a,b⟩ := h
  refine ⟨(-m.1,-m.2),fun h => hm (by
    have eq : m.1 = 0 ∧ m.2 = 0 := by simpa using h
    exact Prod.ext eq.1 eq.2),-k,?_,?_⟩
  · simp only [AllV,dot] at b ⊢
    exact ⟨by linarith [b.1],by linarith [b.2.1],by linarith [b.2.2]⟩
  · simp only [AllV,dot] at a ⊢
    exact ⟨by linarith [a.1],by linarith [a.2.1],by linarith [a.2.2]⟩

private theorem project {e : Pose} {β k d : ℝ} (f : Exterior T β e)
    (h : Beyond T (β+d+π) k) :
    e.Below (-cos (d-e.u)) (-sin (d-e.u)) (-k) := by
  have u := (Chart.test f (β+d+π) (fun x => k ≤ x)).mp h
  rw [show β+d+π-(β+e.u+π)=d-e.u by ring] at u
  unfold Pose.Below
  exact ⟨by linarith only [u.2.1],by linarith only [u.1],by linarith only [u.2.2]⟩

theorem choiceCuts {e f : Pose} {β : ℝ} (g : Exterior U β f)
    (h : AxisChoice U (β+e.u+π) (-e.x) e.z) : e.Cuts f := by
  rcases h with h | h | h
  · left
    simpa only [neg_neg] using project g h
  · rw [show β+e.u+π+2*π/3=β+(e.u+2*π/3)+π by ring] at h
    right; left
    simpa only [plus,neg_neg] using project g h
  · rw [show β+e.u+π-2*π/3=β+(e.u-2*π/3)+π by ring] at h
    right; right
    simpa only [minus,neg_neg] using project g h

theorem exterior_apart {e f : Pose} {β : ℝ} (a : Exterior T β e)
    (b : Exterior U β f) (h : Sep T U) : e.Apart f := by
  rcases chart_separate a b h with ha | hb
  · exact Or.inl (choiceCuts b ha)
  · exact Or.inr (choiceCuts a hb)

end TrianglePacking.Charts
