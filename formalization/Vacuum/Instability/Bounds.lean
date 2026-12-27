module

public import Vacuum.Instability.Homogeneous

/-!
# Individual estimates for a supplied interior

All these tests refer to the same solution on the open strip.
They use the round metric on a fixed two-chart cover, with angular
derivatives at fixed V. The split lapse and the two different
radial losses are kept explicitly.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def cn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (R : ℝ) (f : Label → E) :=
  ∀ y ∈ disk, ContDiffAt ℝ n f y ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k f y‖ ≤ R

def dvAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Label → E) (v : ℝ) (y : Label) := deriv (fun w => f w y) v

structure Losses where
  p : ℝ
  δ : ℝ
  positive : 0 < p ∧ 0 < δ ∧ δ < 1/4

namespace InteriorInput
variable (I : InteriorInput)

def metricError (o : Sky) (v : ℝ) (y : Label) := I.g o v y - (1+v)^2 • round y
def splitError (v : ℝ) := I.spherical v + I.κ * Real.log (-v)

def incoming (s : ℕ) (p εSR E : ℝ) :=
  ∀ x ∈ Ioc (0:ℝ) (1/2), ∀ j,
    let o := pole j
    let W := E * x^(-(εSR^((9:ℝ)/10)))
    |I.splitError (-x)| ≤ E ∧ |x * deriv I.splitError (-x)| ≤ E ∧
    cn 0 E (I.h o (-x)) ∧ cn s E (I.metricError o (-x)) ∧ cn s E (I.b o (-x)) ∧
    cn s W (I.h o (-x)) ∧ cn s W (x • dvAt (I.h o) (-x)) ∧
    cn s (E*x^((1:ℝ)/4)) (I.advected o (-x)) ∧
    cn s (E*x^(-p-2*I.κ)) (dvAt (I.metricError o) (-x)) ∧
    cn s (E*x^(-50*p*((s:ℝ)+3)-2*I.κ)) (dvAt (I.b o) (-x))

def central (s : ℕ) (δ E : ℝ) :=
  ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ j,
    let o := pole j
    let v := r-1
    let L := E * r^(1-δ)
    let H := E * r^(-δ)
    cn s L (I.logΩ o v) ∧ cn s L (r • I.b o v) ∧
    cn s L ((r^2)⁻¹ • I.metricError o v) ∧
    cn s H (dvAt (I.logΩ o) v) ∧ cn s H (r • dvAt (I.b o) v) ∧
    cn s H ((r^2)⁻¹ • dvAt (I.metricError o) v)

def measured (n : ℕ) (b : Losses) (εSR E : ℝ) : Prop :=
  I.classicallyVacuum ∧ I.split ∧ |I.κ| ≤ E ∧
  ∀ s ≤ n, I.incoming s b.p εSR E ∧ I.central s b.δ E

end InteriorInput
end Vacuum.Instability
