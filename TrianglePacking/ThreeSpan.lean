import TrianglePacking.ThreeInterior

/-! Elimination of the case with the center in a triangle, in support
coordinates. No equalities or symmetries of the conjectured optimizer are
used. The two angles z,w below are ordered lifts of separating directions. -/
noncomputable section
namespace TrianglePacking.ThreeLower
open Real

private theorem budget {e : Outer} {a r α : ℝ} (h : Contact e r α)
    (ha : 0 < a) (har : a ≤ r) :
    (α+2*(r-a))*t ≤ 2/9*(t-a) ∧ (α+2*(r-a)) ≤ 10*(e.x-a) := by
  let d := α+2*(r-a)
  have hd : 0 ≤ d := by unfold d; linarith [h.lo]
  have h₁ : d * e.p ≤ e.x - a := by
    unfold d
    nlinarith only [h.turn,mul_le_mul_of_nonneg_left e.short (sub_nonneg.mpr har)]
  have h₂ : d ≤ 2/9 := by
    apply le_of_mul_le_mul_right _ e.pos
    linarith only [h₁,ha,e.slope]
  constructor
  · change d*t ≤ _
    nlinarith only [h₁, mul_le_mul_of_nonneg_left e.slope.le hd,
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr e.depth.le)]
  · change d ≤ _
    nlinarith only [h₁, mul_le_mul_of_nonneg_left
      (show 0.1 ≤ e.p by linarith [e.endpoint,q₃_bounds.1,e.nonneg]) hd]

private theorem deficit_budget {e f : Outer} {r s α β : ℝ}
    (i : Inner) (h : Contact e r α) (k : Contact f s β)
    (ha : i.a ≤ r) (hb : i.b ≤ s) :
    α+2*(r-i.a)+(β+2*(s-i.b)) ≤ deficit f.x := by
  have h₁ := budget h i.ha ha
  have h₂ := budget k i.hb hb
  have h₃ := i.ca.affine i.hb.le
  have h₄ := i.cb.affine i.ha.le
  have ht : 0 < t := by linarith [t_bounds.1]
  apply le_min
  · have hs : α+2*(r-i.a) ≤ 10*i.b := by
      apply le_of_mul_le_mul_right _ ht
      nlinarith only [h₁.1,h₃, mul_le_mul_of_nonneg_left t_bounds.1.le i.hb.le, i.hb]
    linarith only [hs,h₂.2]
  · apply le_of_mul_le_mul_right _ ht
    linarith only [h₁.1,h₂.1,h₃,h₄,ht]

/-- One interior triangle and two exterior ones. The latter are named so
that e supplies their separating side. The sector can be reflected so
that z ≤ w. The span hypothesis is the triangle inequality for directions. -/
theorem noInterior (i : Inner) (e f : Outer) (θ z w r s α β : ℝ)
    (ab : SideTest e f θ)
    (hz : Sector i.a i.b i.c z r) (hw : Sector i.a i.b i.c w s)
    (h : Contact e r α) (k : Contact f s β)
    (span : π-θ ≤ w-z+α+β) : False := by
  have hp := Real.pi_gt_three
  have hc : H ≤ 3*i.c := by linarith [i.total,i.ac,i.bc]
  have hcpos : 0 < i.c := i.ha.trans_le i.ac
  have hl := hz.escape i.ha hc (h.support.trans e.depth.le)
  have hr := hw.reverse.escape i.hb hc (k.support.trans f.depth.le)
  have hang := ab.gap
  have hgap : 2*π/3 < w-z + 4/9 := by
    linarith only [hang,span,h.cap,k.cap,deficit_nonneg f.nonneg]
  have ha := hz.near i.ha i.hb hcpos hl (by linarith)
  have hb := hw.reverse.near i.hb i.ha hcpos hr (by linarith)
  have hcl : H-2*t ≤ i.c := by
    linarith only [ha,hb,i.total,h.support,k.support,e.depth,f.depth]
  have v := hz.drift i.ha hcl hl ha
  have u := hw.reverse.drift i.hb hcl hr hb
  linarith only [v,u,deficit_budget i h k ha hb,span,hang]

end TrianglePacking.ThreeLower
