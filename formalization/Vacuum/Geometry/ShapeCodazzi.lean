module

public import Vacuum.Geometry.SpinCodazzi
public import Vacuum.Geometry.SpinCorrected
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The two real Codazzi equations as a single spin-one equation. The
outgoing shape is allowed an antisymmetric part. It is recorded with
half the trace in a spin-zero complex scalar. No foliation by
surfaces tangent to the parallel screen is assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped ComplexConjugate

variable (M : Lorentz) (E : Tetrad)

def shapeShear (a : Slot) (x : Vec) : ℂ :=
  ⟨(rot M E 2 a 2 x - rot M E 3 a 3 x)/2,
    (rot M E 2 a 3 x + rot M E 3 a 2 x)/2⟩

def shapeScalar (a : Slot) (x : Vec) : ℂ :=
  ⟨(rot M E 2 a 2 x + rot M E 3 a 3 x)/2,
    (rot M E 2 a 3 x - rot M E 3 a 2 x)/2⟩

def boostPair (x : Vec) : ℂ := ⟨boost M E 2 x,boost M E 3 x⟩

def screenSpin (x : Vec) : ℂ := ⟨rot M E 3 2 3 x,rot M E 2 2 3 x⟩

def horizontalDiv (f : Vec → ℂ) (x : Vec) :=
  barMD E x f + 2 * screenSpin M E x * f x

def codazziW (a : Slot) (x : Vec) :=
  if a = 0 then W M E x 1 else conj (W M E x 3)

def codazziLower (a : Slot) (x : Vec) :=
  (orientation a : ℂ) * (conj (boostPair M E x) * shapeShear M E a x -
    boostPair M E x * shapeScalar M E a x) - codazziW M E a x

theorem shearN_eq : shapeShear M E 0 = Bm M E := rfl

theorem shearL_eq : shapeShear M E 1 = fun x => conj (Cbar M E x) := by
  funext x
  apply Complex.ext <;> simp [shapeShear,Cbar]
  ring

theorem scalarL_eq : shapeScalar M E 1 = fun x => conj (onM M E x Coefficients.C) := by
  funext x
  apply Complex.ext <;> simp [shapeScalar,onM,rot,coeff,Coefficients.C] <;> ring

variable {M E} {x : Vec} {a : Slot}

theorem OpticalAt.scalarN_eq (h : OpticalAt M E x) :
    shapeScalar M E 0 x = ↑(trN M E x)/2 := by
  apply Complex.ext <;> simp [shapeScalar,trN,h.rot_symm 3 2]

theorem FrameTwo.shear_diff (h : FrameTwo M E x) (a : Slot) :
    DifferentiableAt ℝ (shapeShear M E a) x :=
  mk_diff (div_diff ((h.rot_diff 2 a 2).fun_sub (h.rot_diff 3 a 3)) 2)
    (div_diff ((h.rot_diff 2 a 3).fun_add (h.rot_diff 3 a 2)) 2)

theorem FrameTwo.scalar_diff (h : FrameTwo M E x) (a : Slot) :
    DifferentiableAt ℝ (shapeScalar M E a) x :=
  mk_diff (div_diff ((h.rot_diff 2 a 2).fun_add (h.rot_diff 3 a 3)) 2)
    (div_diff ((h.rot_diff 2 a 3).fun_sub (h.rot_diff 3 a 2)) 2)

theorem FrameTwo.d_shear (h : FrameTwo M E x) (a : Slot) (v : Vec) :
    D v (shapeShear M E a) x =
      ⟨(D v (rot M E 2 a 2) x - D v (rot M E 3 a 3) x)/2,
        (D v (rot M E 2 a 3) x + D v (rot M E 3 a 2) x)/2⟩ := by
  have hl := (h.rot_diff 2 a 2).fun_sub (h.rot_diff 3 a 3)
  have hr := (h.rot_diff 2 a 3).fun_add (h.rot_diff 3 a 2)
  unfold shapeShear
  rw [D_mk (div_diff hl 2) (div_diff hr 2),D_div hl,D_div hr,
    D_sub _ (h.rot_diff 2 a 2) (h.rot_diff 3 a 3),
    D_add _ (h.rot_diff 2 a 3) (h.rot_diff 3 a 2)]

theorem FrameTwo.d_scalar (h : FrameTwo M E x) (a : Slot) (v : Vec) :
    D v (shapeScalar M E a) x =
      ⟨(D v (rot M E 2 a 2) x + D v (rot M E 3 a 3) x)/2,
        (D v (rot M E 2 a 3) x - D v (rot M E 3 a 2) x)/2⟩ := by
  have hl := (h.rot_diff 2 a 2).fun_add (h.rot_diff 3 a 3)
  have hr := (h.rot_diff 2 a 3).fun_sub (h.rot_diff 3 a 2)
  unfold shapeScalar
  rw [D_mk (div_diff hl 2) (div_diff hr 2),D_div hl,D_div hr,
    D_add _ (h.rot_diff 2 a 2) (h.rot_diff 3 a 3),
    D_sub _ (h.rot_diff 2 a 3) (h.rot_diff 3 a 2)]

theorem NullAt.codazzi_slots (h : NullAt M E x) (hv : M.IsVacuum) (ha : Normal a) :
    (codazziW M E a x).re = components M E x 2 3 3 a ∧
    (codazziW M E a x).im = -components M E x 2 3 2 a := by
  rcases ha with rfl|rfl <;> simp [h.table hv,codazziW,write,code,Spin.table]

theorem OpticalAt.shape_codazzi (h : OpticalAt M E x) (hv : M.IsVacuum) (ha : Normal a) :
    horizontalDiv M E (shapeShear M E a) x =
      mD E x (shapeScalar M E a) + codazziLower M E a x := by
  have hu := h.codazzi (i:=2) (j:=3) (k:=2) ha
  have hv' := h.codazzi (i:=2) (j:=3) (k:=3) ha
  obtain ⟨h₁,h₂⟩ := h.here.codazzi_slots hv ha
  simp only [projected,h.diag,h.skew _ 3 2] at hu hv'
  unfold horizontalDiv barMD mD codazziLower
  rw [h.d_shear,h.d_shear,h.d_scalar,h.d_scalar]
  apply Complex.ext <;>
    simp only [screenSpin,boostPair,shapeShear,shapeScalar,add_re,sub_re,mul_re,
      add_im,sub_im,mul_im,I_re,I_im,conj_re,conj_im,ofReal_re,ofReal_im,h₁,h₂,
      Complex.re_ofNat,Complex.im_ofNat]
  · linear_combination -hv'
  · linear_combination hu

end Vacuum.Geometry.Spin
