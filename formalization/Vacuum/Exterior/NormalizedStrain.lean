module

public import Vacuum.Exterior.NormalizedLimit

/-!
Rescaling the scalar constraint without dividing by the damping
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

theorem positive_round (y : Label) : (Instability.round y).PosDef := by
  rw [round_eq]
  exact Matrix.PosDef.one.smul (sq_pos_of_pos (w_pos y))

theorem trace_eq {g : Two} {b : One} {y : Label} (hg : ∀ z, (g z).PosDef)
    (hd : DifferentiableAt ℝ g y) :
    divV g b y = (1/2:ℝ) • ((g y)⁻¹ * lie b g y).trace := by
  rw [Change.lie_trace (A := ⟨g,b,0,0,0⟩) hg hd]
  simp only [Front.δ,smul_eq_mul]
  ring

theorem lie_scale {g : Two} {b : One} {y : Label}
    (hd : DifferentiableAt ℝ g y) (hb : DifferentiableAt ℝ b y) (r : ℝ) :
    lie (r • b) g y = r • lie b g y := by
  have hs : DifferentiableAt ℝ (r • b) y := hb.const_smul r
  rw [Front.lie_formula _ hd,Front.lie_formula _ hd,Change.jac_eq hs,Change.jac_eq hb,
    fderiv_const_smul hb,map_smul,Pi.smul_apply,D,map_smul,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_add]
  rfl

theorem div_scale {g : Two} {b : One} (hg : ∀ z, (g z).PosDef)
    (hd : Differentiable ℝ g) (hb : Differentiable ℝ b) (r : ℝ) :
    divV g (r • b) = r • divV g b := by
  funext y
  rw [Pi.smul_apply,trace_eq hg (hd y),trace_eq hg (hd y),lie_scale (hd y) (hb y),
    Matrix.mul_smul,Matrix.trace_smul,smul_comm]

theorem strain_scale {g : Two} {b : One} (hg : ∀ z, (g z).PosDef)
    (hd : Differentiable ℝ g) (hb : Differentiable ℝ b) (r : ℝ) (y : Label) :
    Latitude.strain g (r • b) y = r^2 * Latitude.strain g b y := by
  unfold Latitude.strain
  rw [square_trace (hg y) (symmetric_strain hg _ _),square_trace (hg y) (symmetric_strain hg _ _)]
  have he : deformation g (r • b) y = r • deformation g b y := by
    rw [deformation,deformation,lie_scale (hd y) (hb y),div_scale hg hd hb,
      Pi.smul_apply,smul_eq_mul,mul_smul,smul_sub]
  rw [he,Matrix.mul_smul,smul_pow,Matrix.trace_smul,smul_eq_mul]

theorem act_scale {f : Scalar} {b : One} {y : Label}
    (hf : DifferentiableAt ℝ f y) (r : ℝ) :
    act (r • b) (r • f) y = r^2 * act b f y := by
  rw [act,act,D,D,fderiv_const_smul hf,Pi.smul_apply,map_smul]
  change r • (r • (fderiv ℝ f y) (b y)) = _
  simp only [smul_eq_mul,pow_two,mul_assoc]

variable {l : Filter (Sample J i C)} [l.NeBot]

namespace Cluster
variable (z : Cluster l) {a : Sample J i C → Label} {y : Label}
include z

theorem divergence (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => divV (d.g j) (d.B j))
      (divV Instability.round (z.B j)) := by
  refine (((((z.jets_g j ha).inv (positive_round y).det_pos.ne').mul
    (z.lie j ha)).tr).scale (1/2)).congr ?_ ?_
  · filter_upwards [z.cut,(z.metric_control j).1] with d hc hd
    exact Eventually.of_forall fun x => trace_eq (g := d.g j)
      (fun w => (hc.2 _ w).1) (hd.differentiable (by norm_num) x)
  exact Eventually.of_forall fun x => trace_eq positive_round
    ((round_smooth 1).differentiable one_ne_zero x)

theorem shear (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => deformation (d.g j) (d.B j))
      (deformation Instability.round (z.B j)) := by
  have ht := (z.lie j ha).add (((z.jets_g j ha).smul (z.divergence j ha)).scale (-1))
  simpa only [neg_one_smul,← sub_eq_add_neg,deformation] using! ht

theorem strain (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => Latitude.strain (d.g j) (d.B j))
      (Latitude.strain Instability.round (z.B j)) := by
  have he := ((z.jets_g j ha).inv (positive_round y).det_pos.ne').mul (z.shear j ha)
  refine (he.mul he).tr.congr ?_ ?_
  · filter_upwards [z.cut] with d hc
    apply Eventually.of_forall
    intro x
    have hg : ∀ z, (d.g j z).PosDef := fun z => (hc.2 _ z).1
    exact (square_trace (hg x) (symmetric_strain hg (d.B j) x)).trans
      (congrArg Matrix.trace (pow_two _))
  exact Eventually.of_forall fun x =>
    (square_trace (positive_round x) (symmetric_strain positive_round (z.B j) x)).trans
      (congrArg Matrix.trace (pow_two _))
end Cluster

def remainder (g : Two) (B : One) (k : ℝ) (y : Label) :=
  act B (divV g B) y + divV g B y ^ 2/2 + Latitude.strain g B y/4 + 2*k*divV g B y

namespace Cluster
variable (z : Cluster l) {a : Sample J i C → Label} {y : Label}
include z

theorem law (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    ∀ᶠ d in l, divV (d.g j) (d.B j) (a d) =
      -4*d.k + d.ε*remainder (d.g j) (d.B j) d.k (a d) := by
  filter_upwards [z.scalar,z.cut,(z.metric_control j).1,(control_B l j).1,
    (z.divergence j ha).there] with d hh hc hd hb hf
  have hg : ∀ x, (d.g j x).PosDef := fun x => (hc.2 _ x).1
  have hd' := hd.differentiable (by norm_num)
  have hb' := hb.differentiable (by norm_num)
  have h : divV (d.g j) (d.I.trace.b (pole j)) (a d) -
      act (d.I.trace.b (pole j)) (divV (d.g j) (d.I.trace.b (pole j))) (a d) =
      divV (d.g j) (d.I.trace.b (pole j)) (a d)^2/2 +
      Latitude.strain (d.g j) (d.I.trace.b (pole j)) (a d)/4 +
      d.I.κ * (2*divV (d.g j) (d.I.trace.b (pole j)) (a d) - 4) :=
    hh (pole j) (a d)
  rw [d.shift,d.lapse,div_scale hg hd' hb',act_scale hf,strain_scale hg hd' hb'] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ d.positive.ne'
  unfold remainder
  linear_combination h

theorem nonlinear (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun d => remainder (d.g j) (d.B j) d.k (a d)) l
      (𝓝 (remainder Instability.round (z.B j) z.k y)) := by
  have ht := z.divergence j ha
  exact (((ht.apply (z.jets_B j ha).val).add ((ht.val.pow 2).div_const 2)).add
    ((z.strain j ha).val.div_const 4)).add ((z.lapse.const_mul 2).mul ht.val)

theorem linear (j : Bool) : divV Instability.round (z.B j) = fun _ => -4*z.k := by
  funext x
  have ha : Tendsto (fun _ => x) l (𝓝 x) := tendsto_const_nhds
  have h := ((z.lapse.const_mul (-4)).add (z.small.mul (z.nonlinear j ha))).congr'
    ((z.law j ha).mono fun _ hv => hv.symm)
  rw [zero_mul,add_zero] at h
  exact tendsto_nhds_unique (z.divergence j ha).val h
end Cluster
end Sample
end Latitude
end Vacuum.Exterior
