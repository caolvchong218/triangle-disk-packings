import TrianglePacking.ThreeModel
import TrianglePacking.Frame
import TrianglePacking.Solid
import Mathlib.Algebra.Order.ToIntervalMod

/-! Side charts for Cartesian triangles. A chart remembers all three vertices
but is insensitive to a cyclic change of the distinguished side. -/
noncomputable section
namespace TrianglePacking.Charts
open Real ThreeLower

variable {T U V : Tri} {φ A z r θ B w : ℝ}

def same (T U : Tri) : Prop := ∀ P : Point → Prop, AllV T P ↔ AllV U P

theorem same.refl (T : Tri) : same T T := fun _ => Iff.rfl

theorem same.rot (T : Tri) : same T ⟨T.b,T.c,T.a⟩ := by
  intro P
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem same.rev (T : Tri) : same T ⟨T.c,T.a,T.b⟩ := by
  intro P
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem same.trans (a : same T U) (b : same U V) : same T V := fun p => (a p).trans (b p)

def Chart (T : Tri) (φ A z : ℝ) : Prop :=
  ∃ U : Tri, same T U ∧ UnitTri U ∧ SideFrame U φ A z

theorem Chart.replaceAngle (h : Chart T φ A z) (eq : normal θ = normal φ) : Chart T θ A z := by
  obtain ⟨U,s,u,f⟩ := h
  refine ⟨U,s,u,?_⟩
  constructor
  · rw [eq]; exact f.a
  · rw [eq]; exact f.b
  · rw [eq]; exact f.c
  · rw [eq]; exact f.tc
  · rw [eq]; exact f.ends

theorem Chart.bounds (f : Chart T φ A z) (h : Inside T r) :
    A^2+(z+1/2)^2 ≤ r^2 ∧ A^2+(z-1/2)^2 ≤ r^2 ∧ (A-H)^2+z^2 ≤ r^2 := by
  obtain ⟨U,s,_,k⟩ := f
  exact (k.inside_iff r).mp ((s _).mp h)

theorem Chart.test (f : Chart T φ A z) (θ : ℝ) (P : ℝ → Prop) :
    AllV T (fun p => P (dot (normal θ) p)) ↔
    P (A*cos (θ-φ)+(z+1/2)*sin (θ-φ)) ∧
    P (A*cos (θ-φ)+(z-1/2)*sin (θ-φ)) ∧
    P ((A-H)*cos (θ-φ)+z*sin (θ-φ)) := by
  obtain ⟨U,s,_,k⟩ := f
  exact (s _).trans (k.projections θ P)

def plus (A z : ℝ) := -A/2 + H*(1/2+z)
def minus (A z : ℝ) := -A/2 + H*(1/2-z)
def zp (A z : ℝ) := -H*(A-H/3)-z/2
def zm (A z : ℝ) := H*(A-H/3)-z/2

theorem supportSum (A z : ℝ) : A + plus A z + minus A z = H := by
  unfold plus minus; ring

theorem turnP (A z : ℝ) :
    plus (plus A z) (zp A z) = minus A z ∧ minus (plus A z) (zp A z) = A := by
  unfold plus minus zp
  constructor
  · linear_combination (H/3-A)*H_sq
  · linear_combination (A-H/3)*H_sq

theorem turnM (A z : ℝ) :
    plus (minus A z) (zm A z) = A ∧ minus (minus A z) (zm A z) = plus A z := by
  unfold plus minus zm
  constructor
  · linear_combination (A-H/3)*H_sq
  · linear_combination (H/3-A)*H_sq

/-- Choose a lift of any azimuth to a prescribed interval. -/
theorem lift_angle (base φ : ℝ) :
    ∃ θ : ℝ, base ≤ θ ∧ θ < base + 2*π ∧ normal θ = normal φ := by
  have hp : 0 < 2*π := by linarith [pi_pos]
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico hp φ base
  refine ⟨φ - n • (2*π),h.1,h.2,?_⟩
  simp only [zsmul_eq_mul,normal,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]

def Exterior (T : Tri) (β : ℝ) (e : Pose) : Prop :=
  Chart T (β+e.u+π) (-e.x) e.z

def Central (T : Tri) (β : ℝ) (i : Core) : Prop :=
  ∃ z : ℝ, Chart T β i.a z ∧ i.b = plus i.a z ∧ i.c = minus i.a z

theorem Exterior.fits {β : ℝ} {e : Pose} (f : Exterior T β e) (h : Inside T r) :
    e.Fits r := by
  obtain ⟨ha,hb,hc⟩ := Chart.bounds f h
  unfold Pose.Fits
  exact ⟨by linarith only [hb],by linarith only [ha],by linarith only [hc]⟩

/-- Changing a lift does not rotate the actual triangle. -/
theorem shift {a b : ℝ} (eq : normal a = normal b) (d : ℝ) :
    normal (a+d) = normal (b+d) := by
  have hc : cos a = cos b := congrArg Prod.fst eq
  have hs : sin a = sin b := congrArg Prod.snd eq
  simp only [normal,cos_add,sin_add,hc,hs]

theorem Exterior.recenter {β : ℝ} {e : Pose} (f : Exterior T β e) (offset base : ℝ) :
    ∃ e' : Pose, Exterior T offset e' ∧ base ≤ e'.u ∧ e'.u < base + 2*π := by
  obtain ⟨u,lo,hi,eq⟩ := lift_angle base (β+e.u-offset)
  refine ⟨⟨u,e.x,e.z,e.hx⟩,?_,lo,hi⟩
  apply Chart.replaceAngle f
  change normal (offset + u + π) = _
  rw [show offset+u+π = u+(offset+π) by ring,shift eq,show β+e.u-offset+(offset+π) = β+e.u+π by ring]

end TrianglePacking.Charts
