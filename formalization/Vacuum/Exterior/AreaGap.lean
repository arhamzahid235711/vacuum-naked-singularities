module

public import Vacuum.Exterior.AxialArea

/-!
Cancellation of the second-order error when changing the area form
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

namespace Sample
open Latitude.Slice Incoming
variable {O : Orders} {J : Options O} {i : Prescription} {C : ℝ}

open Vacuum.Exterior.Angular

theorem raised_difference {g q H : Screen} {r : ℝ} (hg : g.PosDef) (hq : q.PosDef)
    (he : g = q + r • H) (A T : Screen) :
    g⁻¹ * (A+r • T) - q⁻¹ * A = r • (g⁻¹ * T - g⁻¹ * H * q⁻¹ * A) := by
  have hm : r • H = g-q := by rw [he];abel
  rw [mul_add,Matrix.mul_smul,smul_sub,← Matrix.smul_mul _ _ A,← Matrix.smul_mul _ _ q⁻¹,← Matrix.mul_smul _ _ H,
    hm,mul_sub,sub_mul,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hg.det_pos.ne'),one_mul,
    Matrix.mul_assoc g⁻¹ q,Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hq.det_pos.ne'),
    mul_one,sub_mul]
  abel

def correction (g h : Two) (v : Label) (x : Label) :=
  ((g x)⁻¹ * D v h x - (g x)⁻¹ * h x * (Instability.round x)⁻¹ * D v Instability.round x).trace / 2

theorem metric_error {g h : Two} {x : Label} {r : ℝ}
    (hg : ∀ y, (g y).PosDef) (hh : DifferentiableAt ℝ h x)
    (he : g = Instability.round + r • h) (b : One) :
    divV g b x - divV Instability.round b x = r * correction g h (b x) x := by
  have hd := (round_smooth 1).differentiable one_ne_zero x
  have hs : DifferentiableAt ℝ (r • h) x := hh.const_smul r
  have hf : DifferentiableAt ℝ g x := he.symm ▸ hd.add hs
  have ha : 2 * divV g b x = 2*(Front.jac b x).trace + ((g x)⁻¹ * D (b x) g x).trace :=
    (Front.mk g b 0 0 0).divergence_decomposition hg hf
  have hb : 2 * divV Instability.round b x = 2*(Front.jac b x).trace +
      ((Instability.round x)⁻¹ * D (b x) Instability.round x).trace :=
    (Front.mk Instability.round b 0 0 0).divergence_decomposition positive_round hd
  have ht := congrArg Matrix.trace (raised_difference (hg x) (positive_round x) (r := r)
    (H := h x) (congrFun he x) (D (b x) Instability.round x) (D (b x) h x))
  have hc : D (b x) g x = D (b x) Instability.round x + r • D (b x) h x := by
    rw [D,he,fderiv_add hd hs,fderiv_const_smul hh]
    rfl
  rw [← hc,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at ht
  unfold correction
  linarith

variable {l : Filter (Sample J i C)} [l.NeBot]

namespace Cluster
variable (z : Cluster l) {a : Sample J i C → Label} {y : Label}
include z

theorem area_cancel (j : Bool) (y : Label) :
    correction Instability.round (z.H j) (z.B j y) y = 0 := by
  rw [correction,z.rotation,rotate_round,mul_zero,sub_zero,round_inverse,Matrix.smul_mul,one_mul,
    Matrix.trace_smul,(z.area j).derivative ((z.smooth_H j).differentiable (by norm_num) y),
    smul_zero,zero_div]

theorem area_limit (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun d => correction (d.g j) (d.H j) (d.B j (a d)) (a d)) l (𝓝 0) := by
  have ht := (z.jets_B j ha).val
  have hh := z.jets_H j ha
  have hg := ((z.jets_g j ha).inv (positive_round y).det_pos.ne').val
  have hq : First l a y (fun _ => Instability.round) Instability.round := by
    have hd := (round_smooth 1).differentiable one_ne_zero
    exact ⟨hd _,Eventually.of_forall fun _ => hd _,hd.continuous.continuousAt.tendsto.comp ha,
      ((round_smooth 1).continuous_fderiv one_ne_zero).continuousAt.tendsto.comp ha⟩
  have h₁ := hg.mul (hh.apply ht)
  have h₂ := ((hg.mul hh.val).mul (hq.inv (positive_round y).det_pos.ne').val).mul (hq.apply ht)
  rw [← z.area_cancel j y]
  exact ((trace_smooth 1).continuous.continuousAt.tendsto.comp (h₁.sub h₂)).div_const 2

theorem area_error (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun d => (divV (d.g j) (d.B j) (a d) -
      divV Instability.round (d.B j) (a d)) / d.ε) l (𝓝 0) := by
  refine (z.area_limit j ha).congr' ?_
  filter_upwards [z.cut,(z.jets_H j ha).there] with d hc hh
  rw [metric_error (g := d.g j) (fun x => (hc.2 _ x).1) hh (d.metric j),
    mul_div_cancel_left₀ _ d.positive.ne']

theorem remainder_limit (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun d => remainder (d.g j) (d.B j) d.k (a d)) l
      (𝓝 (Latitude.strain Instability.round (z.B j) y / 4)) := by
  have ht := z.nonlinear j ha
  simpa [remainder,z.linear,z.zero,act,D] using ht
end Cluster
end Sample
end Latitude
end Vacuum.Exterior
