module

public import Vacuum.Exterior.FirstVariation

/-!
The two stereographic realizations of the axial field
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

/-- The scaling agrees with the marking by a unit orthogonal basis at
each pole. Reflection of the third coordinate selects the second chart. -/
def r2 (x : Label) := (x 0)^2 + (x 1)^2
def w (x : Label) := 4 / (4+r2 x)
def lat (s : ℝ) (x : Label) := s * (2*w x - 1)
def sky (s : ℝ) (x : Label) : Space := !₂[w x*x 0,w x*x 1,lat s x]

theorem w_pos (x : Label) : 0 < w x := by unfold w r2; positivity

theorem w_id (x : Label) : w x * (4+r2 x) = 4 := by
  exact div_mul_cancel₀ 4 (by unfold r2; positivity)

theorem w_le (x : Label) : w x ≤ 1 := by
  rw [w,div_le_iff₀ (by unfold r2; positivity),one_mul]
  exact le_add_of_nonneg_right (by unfold r2; positivity)

variable {s : ℝ}

theorem unit_sky (hs : s^2 = 1) (x : Label) : ‖sky s x‖^2 = 1 := by
  simp only [sky,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  simp [lat,mul_pow,hs]
  have hw := w_id x
  unfold r2 at hw
  linear_combination w x * hw

theorem sky_height (s : ℝ) (x : Label) : height (sky s x) = lat s x := by
  simp [height,Axial.axis,sky,PiLp.inner_apply,Fin.sum_univ_succ]

theorem w_smooth (n : WithTop ℕ∞) : ContDiff ℝ n w := by
  have h (x : Label) : 4 + r2 x ≠ 0 := by unfold r2; positivity
  unfold w
  exact contDiff_const.div (by unfold r2; fun_prop) h

def flatten : Space ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _

theorem sky_smooth (n : WithTop ℕ∞) (s : ℝ) : ContDiff ℝ n (sky s) := by
  have hw := w_smooth n
  have h : ContDiff ℝ n (flatten ∘ sky s) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [flatten,sky,lat] <;> fun_prop
  exact (flatten.symm.contDiff.comp h : ContDiff ℝ n _)


def dot (x v : Label) := x 0 * v 0 + x 1 * v 1
def dw (x v : Label) := -w x ^ 2/2 * dot x v

def tangent (s : ℝ) (x v : Label) : Space :=
  !₂[dw x v * x 0 + w x * v 0,dw x v * x 1 + w x * v 1,s * (2*dw x v)]

theorem derivative_w (x v : Label) :
    HasDerivAt (fun a => w (move x v a)) (dw x v) 0 := by
  have hd (i : Fin 2) : HasDerivAt (fun a => move x v a i) (v i) 0 :=
    hasDerivAt_pi.mp (move_deriv x v) i
  have hu := (hasDerivAt_const (0:ℝ) (4:ℝ)).div
    ((((hd 0).pow 2).add ((hd 1).pow 2)).const_add 4)
    (by simp only [Pi.pow_apply,Pi.add_apply]; positivity)
  simp only [Pi.pow_apply,Pi.add_apply,move_zero, Nat.reduceSub,pow_one] at hu
  convert! hu using 1
  simp [dw,w,r2,dot]
  field_simp
  ring

theorem derivative_sky (s : ℝ) (x v : Label) :
    fderiv ℝ (sky s) x v = tangent s x v := by
  have hd (i : Fin 2) : HasDerivAt (fun a => move x v a i) (v i) 0 :=
    hasDerivAt_pi.mp (move_deriv x v) i
  have h (i : Fin 2) := (derivative_w x v).mul (hd i)
  have hz := (((derivative_w x v).const_mul 2).sub_const 1).const_mul s
  have ha : HasDerivAt (fun t => flatten (sky s (move x v t))) (flatten (tangent s x v)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa only [move_zero] using! h 0
    · simpa only [move_zero] using! h 1
    · exact hz
  have hb := (((sky_smooth 1 s).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
    (move_deriv x v))
  have he := (flatten.hasFDerivAt.comp_hasDerivAt _ hb).unique ha
  simp only [move_zero] at he
  exact flatten.injective he

theorem norm_sky (hs : s^2 = 1) (x v : Label) :
    ‖fderiv ℝ (sky s) x v‖^2 = (w x)^2 * r2 v := by
  rw [derivative_sky]
  simp [EuclideanSpace.norm_sq_eq,tangent,Fin.sum_univ_succ,mul_pow,hs,dw]
  have hw := w_id x
  unfold r2 at *
  unfold dot
  linear_combination w x ^ 3 / 4 * (x 0*v 0+x 1*v 1)^2 * hw


def drift (s : ℝ) (J : ℝ → Jet) (x : Label) : Label :=
  let j := J (lat s x)
  ![-s*j.p*x 0 - j.h*x 1,-s*j.p*x 1 + j.h*x 0]

theorem dw_drift (s : ℝ) (J : ℝ → Jet) (x : Label) :
    dw x (drift s J x) = 2*s*(J (lat s x)).p*w x*(1-w x) := by
  simp [dw,dot,drift]
  have h := w_id x
  unfold r2 at h
  linear_combination (s * (J (lat s x)).p * w x / 2) * h

theorem chart_velocity (hs : s^2 = 1) (J : ℝ → Jet) (x : Label) :
    fderiv ℝ (sky s) x (drift s J x) =
      (J (height (sky s x))).velocity (sky s x) := by
  rw [derivative_sky,sky_height,Jet.velocity,Axial.field,sky_height]
  ext i
  simp only [tangent,dw_drift]
  fin_cases i <;> simp [drift,sky,Axial.axis,turn_apply]
  · unfold lat
    ring
  · unfold lat
    ring
  · unfold lat
    linear_combination (J (s * (2*w x-1))).p * (hs)

theorem radial_deriv (s : ℝ) (J : ℝ → Jet) (x : Label) :
    fderiv ℝ r2 x (drift s J x) = -2*s*(J (lat s x)).p*r2 x := by
  have hc : Differentiable ℝ r2 := by unfold r2; fun_prop
  let u := drift s J x
  have h := (hc _).hasFDerivAt.comp_hasDerivAt _ (move_deriv x u)
  have hd (i : Fin 2) := hasDerivAt_pi.mp (move_deriv x u) i
  have he := h.unique (((hd 0).pow 2).add ((hd 1).pow 2))
  simp only [move_zero] at he
  rw [show drift s J x = u from rfl,he]
  simp [u,drift,r2]
  ring

end Rotation
end Vacuum.Exterior
