module

public import Vacuum.Optical.Ray
public import Vacuum.Geometry.MetricLimit
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp

/-!
# Dependence on the first jet

Write the curvature density as a continuous function of the compactified
first jet plus a continuous matrix multiplier times the second derivative
of the conformal metric. In particular no second derivative of the area
factor is required. We use the adjugate on all matrices and identify it
with the inverse only on the determinant-one locus.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

/-- The tuple (u, (F,F'), C, C'). -/
abbrev CutJet := ℝ × (ℝ × ℝ) × Screen × Screen

def Ray.jet (q : Ray) (u : ℝ) : CutJet :=
  (u,(q.F u,deriv q.F u),q.C u,sdiff q.C u)

namespace CutJet

def speed (p : CutJet) := p.2.1.1 + p.1*(1-p.1)*p.2.1.2
def metric (p : CutJet) := p.2.1.1 ^ 2 • p.2.2.1
def shearField (p : CutJet) := (1/2:ℝ) • (p.2.2.1.adjugate * p.2.2.2)
def multiplier (p : CutJet) := (-(1-p.1)*p.1/2) • p.2.2.1.adjugate
def regularTerm (p : CutJet) :=
  -(multiplier p * (p.2.2.2 * (p.2.2.1.adjugate * p.2.2.2))) -
    ((1-p.1)*(2*(1+p.1*p.2.1.2/p.2.1.1))) • shearField p

theorem speed_cont : Continuous speed := by unfold speed; fun_prop
theorem metric_cont : Continuous metric := by unfold metric; fun_prop
theorem adj_cont : Continuous (fun p : CutJet => p.2.2.1.adjugate) :=
  (continuous_snd.snd.fst).matrix_adjugate
theorem shear_cont : Continuous shearField :=
  (continuous_const (y := (1/2:ℝ))).smul (adj_cont.mul continuous_snd.snd.snd)
theorem multiplier_cont : Continuous multiplier :=
  (show Continuous (fun p : CutJet => -(1-p.1)*p.1/2) by fun_prop).smul adj_cont

theorem regular_cont {p : CutJet} (positive : 0 < p.2.1.1) :
    ContinuousAt regularTerm p := by
  have nz := positive.ne'
  have hc : ContinuousAt (fun t : CutJet => (1-t.1)*(2*(1+t.1*t.2.1.2/t.2.1.1))) p := by
    fun_prop (disch := assumption)
  exact (multiplier_cont.mul (continuous_snd.snd.snd.mul
      (adj_cont.mul continuous_snd.snd.snd))).neg.continuousAt.sub
        (hc.smul shear_cont.continuousAt)

end CutJet


namespace Ray
variable {q : Ray} {u s : ℝ}

theorem Regular.inv_eq (h : q.Regular) (hu : u ∈ Ioo (0:ℝ) 1) :
    (q.C u)⁻¹ = (q.C u).adjugate := by
  rw [Matrix.inv_def,h.unimodular u hu,Ring.inverse_one,one_smul]

theorem Regular.shear_jet (h : q.Regular) (hu : u ∈ Ioo (0:ℝ) 1) :
    q.Y u = (q.jet u).shearField := by
  rw [Y,shear,h.inv_eq hu]
  rfl

theorem Regular.metric_jet (h : q.Regular) (hs : 0 < s) :
    (s^2)⁻¹ • q.G s = (q.jet (compact s)).metric := by
  change _ = (q.F (compact s))^2 • q.C (compact s)
  rw [← h.shape s hs,conformal,h.factor s hs,smul_smul]
  have hp := h.positive _ (compact_mem hs)
  congr 1
  field_simp

theorem Regular.density_jet (h : q.Regular) (hu : u ∈ Ioo (0:ℝ) 1) :
    q.density u =
      (q.jet u).multiplier * sdiff (sdiff q.C) u + (q.jet u).regularTerm := by
  rw [density,D,shear,h.inv_eq hu,h.shear_jet hu]
  unfold CutJet.regularTerm CutJet.multiplier jet
  dsimp only
  rw [Matrix.mul_sub,smul_sub,smul_sub,smul_add,smul_sub,
      Matrix.smul_mul,Matrix.smul_mul]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply]
  ring

end Ray
end Vacuum.Optical
