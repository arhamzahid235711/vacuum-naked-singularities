module

public import Vacuum.Exterior.DriftDifferential

/-!
Conformal metric, divergence and trace-free deformation on a marked chart
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

open Forward
variable {a : Label → ℝ} {s : ℝ} {J : ℝ → Jet} {x : Label}

def metric (a : Label → ℝ) : Angular.Two := fun y => a y • (1 : Screen)
def flatShear (B : Screen) := B + B.transpose - B.trace • (1 : Screen)

theorem metric_pd (ha : ∀ y, 0 < a y) (x : Label) : (metric a x).PosDef :=
  Matrix.PosDef.one.smul (ha x)

theorem metric_inverse (ha : 0 < a x) : (metric a x)⁻¹ = (a x)⁻¹ • (1 : Screen) := by
  have := invertibleOfNonzero ha.ne'
  rw [metric,Matrix.inv_smul _ _ (by simp),invOf_eq_inv]
  simp

theorem metric_diff (hd : DifferentiableAt ℝ a x) : DifferentiableAt ℝ (metric a) x :=
  hd.smul_const _

theorem metric_D (hd : DifferentiableAt ℝ a x) (v : Label) :
    D v (metric a) x = D v a x • (1:Screen) := by
  unfold D metric
  rw [fderiv_smul_const hd,ContinuousLinearMap.smulRight_apply]

theorem metric_div (ha : ∀ y, 0 < a y) (hd : DifferentiableAt ℝ a x)
    (b : Angular.One) :
    Angular.divV (metric a) b x = (Front.jac b x).trace + D (b x) a x / a x := by
  have h := (Front.mk (metric a) b 0 0 0).divergence_decomposition
    (metric_pd ha) (metric_diff hd)
  simp only [Front.δ,metric_inverse (ha x),metric_D hd,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul] at h
  rw [div_eq_mul_inv]
  linarith

theorem metric_deformation (ha : ∀ y, 0 < a y) (hd : DifferentiableAt ℝ a x)
    (b : Angular.One) :
    Angular.deformation (metric a) b x = a x • flatShear (Front.jac b x) := by
  rw [Angular.deformation,Front.lie_formula b (metric_diff hd),metric_div ha hd,
    metric_D hd,metric,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    smul_smul,add_mul,div_mul_cancel₀ _ (ha x).ne',flatShear,smul_sub,smul_add,smul_smul]
  rw [mul_comm ((Front.jac b x).trace),add_smul]
  abel

theorem weight_derivative (x v : Label) :
    D v (fun y => w y ^ 2) x = 2 * w x * dw x v := by
  have hd := ((w_smooth 1).pow 2).differentiable one_ne_zero (move x v 0)
  have he := (hd.hasFDerivAt.comp_hasDerivAt 0 (move_deriv x v)).unique
    ((derivative_w x v).pow 2)
  simpa [D,move_zero] using! he

theorem Velocity.round_div (h : Velocity J) (hs : s^2 = 1) (x : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) :
    Angular.divV Instability.round (drift s J) x = div J (lat s x) := by
  have hp (y : Label) : 0 < w y^2 := sq_pos_of_pos (w_pos y)
  have he : Instability.round = metric (fun y => w y^2) := funext Slice.round_eq
  have hl := ((w_smooth 1).pow 2).differentiable one_ne_zero x
  rw [he,metric_div hp hl,h.jac_trace hs x hd,weight_derivative,dw_drift,div,lap]
  unfold lat
  have hw := w_pos x
  field_simp
  ring

end Latitude
end Vacuum.Exterior
