module

public import Vacuum.Geometry.FrontGauge
public import Vacuum.Geometry.FrontGradient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Trace channel of G5. The field is theta/2 minus the true front
clock background. Tangency is used to transfer its jets to the
ordinary charged spin scalar. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

def reciprocal (x : Vec) : ℂ := ↑((x 1)⁻¹)

def expansion (M : Lorentz) (E : Tetrad) (x : Vec) : ℂ :=
  ↑(trL M E x / 2) - reciprocal x

def shear (M : Lorentz) (E : Tetrad) := shapeShear M E 1

def turnRate (M : Lorentz) (E : Tetrad) := liftReal (rot M E 1 2 3)

def lapse (M : Lorentz) (E : Tetrad) := liftReal (kappa M E)

def gradient (M : Lorentz) (E : Tetrad) (x : Vec) : ℂ :=
  ⟨compensated M E 2 x,compensated M E 3 x⟩

def shearNorm (M : Lorentz) (E : Tetrad) (x : Vec) :=
  shear M E x * conj (shear M E x)

def expansionSource (M : Lorentz) (E : Tetrad) (x : Vec) :=
  lapse M E x * (expansion M E x + reciprocal x) -
    expansion M E x * expansion M E x - shearNorm M E x

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem reciprocal_coeff : Calc.coeff reciprocal :=
  Calc.coeff.real fun _ hx => (coord 1).contDiff.contDiffAt.inv hx.2.ne'

theorem reciprocal_d (hx : x ∈ Calc.patch) (a : Vec) :
    D a reciprocal x = ↑(-((x 1)^2)⁻¹ * a 1) := by
  have hh := (hasDerivAt_inv (show (coord 1) x ≠ 0 from hx.2.ne')).comp_hasFDerivAt x
    (coord 1).hasFDerivAt
  change D _ (fun y => (↑(((fun t : ℝ => t⁻¹) ∘ coord 1) y) : ℂ)) _ = _
  rw [D_ofReal hh.differentiableAt,D,hh.fderiv]; rfl

theorem shear_square (M : Lorentz) (E : Tetrad) (x : Vec) :
    (↑(shearSquare M E x) : ℂ) = 2 * shearNorm M E x := by
  apply Complex.ext <;> simp only [ofReal_re,ofReal_im] <;> simp [shearNorm,shear,shapeShear,shearSquare] <;> ring

theorem expansion_value (h : FrontAt M E x) :
    expansion M E x = shapeScalar M E 1 x - reciprocal x := by
  unfold expansion
  congr 1
  apply Complex.ext <;> simp [shapeScalar,trL,
    h.l_symmetric (by decide : (3:Slot) ≠ 0) (by decide : (2:Slot) ≠ 0)]

theorem expansion_field (h : FrontAt M E x) :
    expansion M E x = conj (connectionField M E .Cm x) := by
  rw [expansion_value h,scalarL_eq]
  simp [connectionField,Entry.extract,deviations,polar,reciprocal,radius,h.front]

theorem expansion_equation (h : FrontAt M E x) (hv : M.IsVacuum)
    (hx : x ∈ Calc.patch) (ht : E 1 x 1 = 1) :
    reduced 1 E (expansion M E) x = expansionSource M E x := by
  have ha := (div_diff h.trace_diff 2)
  rw [← reduced_eq _ _ (h.tangent (by decide)) ht,damped,expansionSource]
  unfold expansion lapse liftReal
  rw [D_sub _ (ofReal_diff ha) (reciprocal_coeff.diff hx),D_ofReal ha,
    D_div h.trace_diff,h.L_trace hv,reciprocal_d hx,ht]
  simp only [ofReal_sub,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat,ofReal_neg,ofReal_inv,
    ofReal_one,shear_square,reciprocal,Nat.cast_one,ofReal_add]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end Vacuum.Geometry.Spin.Spherical.Round.Front
