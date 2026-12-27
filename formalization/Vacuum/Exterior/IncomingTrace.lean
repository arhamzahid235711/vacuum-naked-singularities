module

public import Vacuum.Exterior.MeasuredJets

/-!
The measured inward second form and expansion including one angular derivative
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

variable {I : InteriorInput} {ε p m : ℝ} {v : ℝ} {y : Label} {o : Sky} {j : Bool} {M : Lorentz}

theorem transversal (h : Homogeneous (I.A o) M) (hv : v ∈ Ioo (-1:ℝ) 0) (y : Label) :
    v • dvAt (I.g o) v y = v • dvAt (I.metricError o) v y + (2*v*(1+v)) • Instability.round y := by
  have hd : DifferentiableAt ℝ (fun t => I.g o t y) v := (v_deriv (h.g_diff hv y)).differentiableAt
  have hh := ((((hasDerivAt_id' v).const_add 1).pow 2).smul_const (Instability.round y))
  have he := (hd.hasDerivAt.sub hh).deriv
  change deriv (fun t => I.metricError o t y) v = dvAt (I.g o) v y - _ at he
  unfold dvAt at *
  rw [he]
  norm_num
  module

theorem loss (hi : I.incoming 3 p ε m) (j : Bool) :
    ∀ᶠ v in below,
      cn 3 (m * (-v)^(-p-2*I.κ)) (dvAt (I.metricError (pole j)) v) ∧
      cn 3 (m * (-v)^((1:ℝ)/4)) (I.advected (pole j) v) ∧
      |I.splitError v| ≤ m ∧ |v * deriv I.splitError v| ≤ m := by
  filter_upwards [close] with v hv
  have hh := hi (-v) ⟨neg_pos.mpr hv.2,by linarith [hv.1]⟩ j
  simp only [neg_neg,neg_mul,abs_neg] at hh
  exact ⟨hh.2.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1,hh.1,hh.2.1⟩

theorem transversal_limit (h : Homogeneous (I.A (pole j)) M) (hi : I.incoming 3 p ε m)
    (hp : p + 2*I.κ < 1) (hy : y ∈ disk) :
    First below (still y) y (fun v z => v • dvAt (I.g (pole j)) v z) (fun _ => 0) := by
  have he := small_jet (n := 3) (q := -p-2*I.κ) (f := dvAt (I.metricError (pole j)))
    (by norm_num) (by linarith) hy ((loss hi j).mono fun _ hv => hv.1)
  have ht : Tendsto (fun v : ℝ => 2*v*(1+v)) below (𝓝 0) := by
    simpa using (toward.const_mul 2).mul (toward.const_add 1)
  have hd := (Latitude.Slice.round_smooth 1).differentiable one_ne_zero y
  have hr : First below (still y) y (fun _ => Instability.round) Instability.round :=
    ⟨hd,Eventually.of_forall fun _ => hd,tendsto_const_nhds,tendsto_const_nhds⟩
  refine (he.add (hr.smul (First.const ht))).congr ?_ ?_
  · exact within.mono fun _ hv => Eventually.of_forall (transversal h hv)
  simp

def face (g : Angular.Two) (b : Angular.One) (y : Label) :=
  -g y + (1/2:ℝ) • Angular.lie b g y

theorem shape_limit (ha : I.classicallyVacuum) (h : Homogeneous (I.A (pole j)) M)
    (hi : I.incoming 3 p ε m) (hp : p + 2*I.κ < 1) (hy : y ∈ disk) :
    First below (still y) y (read (Y (I.A (pole j)) M))
      (face (I.trace.g (pole j)) (I.trace.b (pole j))) := by
  have hg := (metric_limit ha hi j y).scale (-1)
  have hl := (lie_limit ha hi j y).scale (1/2)
  have hv := (transversal_limit h hi hp hy).scale (1/2)
  refine ((hg.add hl).add hv).congr ?_ ?_
  · filter_upwards [within] with v ht
    apply Eventually.of_forall
    intro z
    change Y _ _ (point v z) = _
    rw [h.section_shape ht]
    change _ = (-1:ℝ) • read (I.A (pole j)).g v z + (1/2:ℝ) • Angular.lie
      (read (I.A (pole j)).b v) (read (I.A (pole j)).g v) z +
      (1/2:ℝ) • v • dvAt (read (I.A (pole j)).g) v z
    rw [neg_one_smul,smul_smul,show (1/2:ℝ)*v = v/2 by ring]
  apply Eventually.of_forall
  intro z
  simp [face]

end Incoming
end Vacuum.Exterior
