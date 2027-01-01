import TrianglePacking.ThreeSpan
import TrianglePacking.ThreeDirection

/-! # Three triangles in normal coordinates

The exterior chart is expressed in its own orthonormal basis. Its x-coordinate
is the outward normal coordinate. u is the azimuth of the *inward* normal.
The central chart, when needed, fixes the rotation by placing its first two
outward normals at 0 and 2π/3. There is no symmetry assumption on the layout.

The predicates are in physical lengths and angles. In particular the angle
gap and turn inequalities are consequences, not fields, of this model.
See docs/formal-scope.md for the reduction from Cartesian triangles.
-/

noncomputable section
namespace TrianglePacking.ThreeLower
open Real

structure Pose where
  u : ℝ
  x : ℝ
  z : ℝ
  hx : 0 ≤ x

namespace Pose

/-- Vertices (-x,z±1/2) and (-H-x,z) in the local orthonormal frame. -/
def Fits (e : Pose) (r : ℝ) : Prop :=
  e.x^2 + (e.z-1/2)^2 ≤ r^2 ∧ e.x^2 + (e.z+1/2)^2 ≤ r^2 ∧
  (H+e.x)^2 + e.z^2 ≤ r^2

/-- Projection of the three vertices onto the local vector (c,s). -/
def Below (e : Pose) (c s k : ℝ) : Prop :=
  -e.x*c + (e.z-1/2)*s ≤ k ∧ -e.x*c + (e.z+1/2)*s ≤ k ∧
  -(H+e.x)*c + e.z*s ≤ k

/-- Test all three side normals of e on f. The sign reversal in the
projection converts a lower bound on f into an upper bound. -/
def Cuts (e f : Pose) : Prop :=
  f.Below (-cos (e.u-f.u)) (-sin (e.u-f.u)) e.x ∨
  f.Below (-cos (e.u+2*π/3-f.u)) (-sin (e.u+2*π/3-f.u))
    (-(e.x/2 + H*(1/2+e.z))) ∨
  f.Below (-cos (e.u-2*π/3-f.u)) (-sin (e.u-2*π/3-f.u))
    (-(e.x/2 + H*(1/2-e.z)))

def Apart (e f : Pose) := e.Cuts f ∨ f.Cuts e

/-- Drop the two endpoint norm conditions. -/
def outer (e : Pose) {r : ℝ} (hf : e.Fits r) (hr : r^2 < R₃^2) : Outer where
  x := e.x
  p := 1/2 - |e.z|
  nonneg := e.hx
  short := sub_le_self _ (abs_nonneg _)
  vertex := by
    rw [sub_sub_cancel, sq_abs]
    exact hf.2.2.trans_lt hr

variable {e f : Pose} {c s k r : ℝ}

theorem Below.endpoints (h : e.Below c s k) :
    -e.x*c + (1/2-|e.z|)*|s| ≤ k := by
  have low : -(|e.z| * |s|) ≤ e.z*s := by rw [← abs_mul]; exact neg_abs_le _
  rcases le_total 0 s with pos | neg
  · rw [abs_of_nonneg pos] at low ⊢
    linarith only [low,h.2.1]
  · rw [abs_of_nonpos neg] at low ⊢
    linarith only [low,h.1]

theorem Below.apex (h : e.Below c s k) :
    -(H+e.x)*c - |e.z| * |s| ≤ k := by
  have low : -(|e.z| * |s|) ≤ e.z*s := by rw [← abs_mul]; exact neg_abs_le _
  linarith only [h.2.2,low]

theorem Below.floor (h : e.Below c s k) (hc : c ≤ 1) (he : e.Fits r)
    (hr : r^2 < R₃^2) : -e.x ≤ k := by
  have hp : 0 < 1/2-|e.z| := (e.outer he hr).pos
  nlinarith only [h.endpoints,mul_le_mul_of_nonneg_left hc e.hx,
    mul_nonneg hp.le (abs_nonneg s)]

theorem Cuts.toSide (h : e.Cuts f) (he : e.Fits r) (hf : f.Fits r)
    (hr : r^2 < R₃^2) :
    SideTest (e.outer he hr) (f.outer hf hr) (supplement e.u f.u) := by
  rcases h with h | h | h
  · left
    refine ⟨(supplement_range _ _).1, (supplement_range _ _).2, ?_, ?_⟩
    · rw [supplement_cos,supplement_sin,← abs_neg (sin (e.u-f.u))]
      exact h.endpoints
    · rw [supplement_cos,supplement_sin,← abs_neg (sin (e.u-f.u))]
      change -(H+f.x)*(-cos (e.u-f.u)) - (1/2-(1/2-|f.z|))*_ ≤ _
      rw [sub_sub_cancel]
      exact h.apex
  · right
    have k := h.floor (neg_le.mpr (by simpa using neg_one_le_cos (e.u+2*π/3-f.u))) hf hr
    change e.x/2 + H*(1/2-|e.z|) ≤ f.x
    linarith only [k,mul_le_mul_of_nonneg_left (neg_abs_le e.z) H_pos.le]
  · right
    have k := h.floor (neg_le.mpr (by simpa using neg_one_le_cos (e.u-2*π/3-f.u))) hf hr
    change e.x/2 + H*(1/2-|e.z|) ≤ f.x
    linarith only [k,mul_le_mul_of_nonneg_left (le_abs_self e.z) H_pos.le]

theorem Apart.toPair (h : e.Apart f) (he : e.Fits r) (hf : f.Fits r)
    (hr : r^2 < R₃^2) :
    Pair (e.outer he hr) (f.outer hf hr) (supplement e.u f.u) := by
  rcases h with cut | cut
  · exact .inl (cut.toSide he hf hr)
  · rw [supplement_symm]
    exact .inr (cut.toSide hf he hr)

end Pose

/-- An interior triangle, represented by its three signed distances. -/
structure Core where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  ac : a ≤ c
  bc : b ≤ c
  total : a+b+c = H

namespace Core

def Fits (i : Core) (r : ℝ) : Prop :=
  (H-i.b)^2 + (1/2 - (i.a+i.b/2)/H)^2 ≤ r^2 ∧
  (H-i.a)^2 + (1/2 - (i.b+i.a/2)/H)^2 ≤ r^2 ∧
  (H-i.c)^2 + (1/2 - (i.a+i.c/2)/H)^2 ≤ r^2

/-- A line with unit normal at angle z from the central chart's first axis.
The line has strictly positive offset because the origin is interior.
Choose the nearest lift of the reflected exterior normal to z. -/
def Apart (i : Core) (e : Pose) : Prop :=
  ∃ z k : ℝ, 0 < k ∧ Sector i.a i.b i.c z k ∧ |e.u-z| ≤ π ∧
    e.Below (cos (z-e.u)) (sin (z-e.u)) (-k)

def inner (i : Core) {r : ℝ} (hf : i.Fits r) (hr : r^2 < R₃^2) : Inner :=
  ⟨i.a,i.b,i.c,i.ha,i.hb,i.ac,i.bc,i.total,hf.1.trans_lt hr,hf.2.1.trans_lt hr⟩

theorem Apart.elimContact {i : Core} {e : Pose} {r : ℝ} (h : i.Apart e)
    (he : e.Fits r) (hr : r^2 < R₃^2) :
    ∃ z k : ℝ, Sector i.a i.b i.c z k ∧ Contact (e.outer he hr) k |e.u-z| := by
  obtain ⟨z,k,hk,hz,hπ,hb⟩ := h
  refine ⟨z,k,hz,hk,abs_nonneg _,hπ,?_⟩
  change k+(1/2-|e.z|)*sin |e.u-z| ≤ e.x*cos |e.u-z|
  rw [abs_sub_comm e.u z] at hπ ⊢
  have hs := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hπ
  have hh := hb.endpoints
  rcases le_total 0 (z-e.u) with hp | hn
  · rw [abs_of_nonneg hp] at hs ⊢
    rw [abs_of_nonneg hs] at hh
    linarith only [hh]
  · rw [abs_of_nonpos hn,sin_neg] at hs
    rw [abs_of_nonpos hn,sin_neg,cos_neg]
    rw [abs_of_nonpos (by linarith only [hs] : sin (z-e.u) ≤ 0)] at hh
    linarith only [hh]

end Core

def Inner.flip (i : Inner) : Inner :=
  ⟨i.b,i.a,i.c,i.hb,i.ha,i.bc,i.ac,by linarith [i.total],i.cb,i.ca⟩

private theorem centralExcluded {r : ℝ} (hr : r^2 < R₃^2)
    (i : Core) (e f : Pose) (hi : i.Fits r) (he : e.Fits r) (hf : f.Fits r)
    (ei : i.Apart e) (fi : i.Apart f) (sep : e.Cuts f) : False := by
  obtain ⟨z,a,hz,ha⟩ := ei.elimContact he hr
  obtain ⟨w,b,hw,hb⟩ := fi.elimContact hf hr
  have hs := supplement_span e.u f.u z w
  have ab := sep.toSide he hf hr
  rcases le_total z w with pos | neg
  · rw [abs_of_nonneg (sub_nonneg.mpr pos)] at hs
    exact noInterior (i.inner hi hr) _ _ _ _ _ _ _ _ _ ab hz hw ha hb hs
  · rw [abs_of_nonpos (sub_nonpos.mpr neg)] at hs
    exact noInterior (i.inner hi hr).flip _ _ _ _ _ _ _ _ _ ab hz.reverse hw.reverse
      ha hb (by linarith only [hs])

/-- Feasibility in the side-normal charts, up to renumbering. -/
def Layout (r : ℝ) : Prop :=
  0 ≤ r ∧
  ((∃ a b c : Pose, a.Fits r ∧ b.Fits r ∧ c.Fits r ∧ a.Apart b ∧ b.Apart c ∧ c.Apart a) ∨
   (∃ i : Core, ∃ e f : Pose, i.Fits r ∧ e.Fits r ∧ f.Fits r ∧
      i.Apart e ∧ i.Apart f ∧ e.Apart f))

theorem lowerThreeCharts {r : ℝ} (layout : Layout r) : R₃ ≤ r := by
  by_contra! small
  have hr : r^2 < R₃^2 := by
    nlinarith only [mul_pos (sub_pos.mpr small)
      (show 0 < R₃ + r by linarith [radius_pos,layout.1])]
  rcases layout.2 with ⟨a,b,c,ha,hb,hc,ab,bc,ca⟩ | ⟨i,e,f,hi,he,hf,ei,fi,ef⟩
  · exact noThreeExterior (a.outer ha hr) (b.outer hb hr) (c.outer hc hr)
      (normal a.u) (normal b.u) (normal c.u) (normal_unit _) (normal_unit _) (normal_unit _)
      (supplement a.u b.u) (supplement b.u c.u) (supplement c.u a.u)
      (supplement_range _ _).1 (supplement_range _ _).1 (supplement_range _ _).1
      (normal_dot _ _) (normal_dot _ _) (normal_dot _ _)
      (ab.toPair ha hb hr) (bc.toPair hb hc hr) (ca.toPair hc ha hr)
  · rcases ef with h | h
    · exact centralExcluded hr i e f hi he hf ei fi h
    · exact centralExcluded hr i f e hi hf he fi ei h

end TrianglePacking.ThreeLower
