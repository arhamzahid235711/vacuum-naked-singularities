module

public import Vacuum.Exterior.Weak

/-!
# Scalar distributional tests for the physical structure equations

The Lie transport terms are moved to the right before testing.
The regularity class does not ask for derivatives along u of the
incoming shear or along v of the outgoing shear.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Angular Instability
namespace Rectangle
variable (R : Rectangle) (S : State)

def null (F G : Slice → Scalar) :=
  R.V (fun t => F (S t)) (fun t => G (S t))

def along (F G : Slice → Scalar) :=
  R.U (fun t => F (S t)) (fun t => G (S t) - act (S t).b (F (S t)))

def metricRows : Prop :=
  (∀ i j, R.V (fun t y => (S t).g y i j) (fun t y => 2*(S t).L y i j) ∧
    R.U (fun t y => (S t).g y i j)
      (fun t y => 2*(S t).N y i j - lie (S t).b (S t).g y i j)) ∧
  (∀ i, R.V (fun t y => (S t).b y i) (fun t y => (S t).bV y i)) ∧
  R.null S Slice.l Slice.a ∧ R.along S Slice.l Slice.c

def torsionRows : Prop :=
  (∀ i, R.V (fun t y => (S t).η y i) (fun t y => (S t).ηV y i) ∧
    R.U (fun t y => (S t).ν y i)
      (fun t y => (S t).νU y i - lieOne (S t).b (S t).ν y i)) ∧
  R.along S Slice.a Slice.aU ∧ R.null S Slice.c Slice.cV

def opticalRows : Prop :=
  R.null S Slice.p Slice.pV ∧ R.along S Slice.q Slice.qU ∧
  R.along S Slice.p (fun A => A.cross A.η) ∧ R.null S Slice.q (fun A => A.cross A.ν) ∧
  ∀ i j,
    R.U (fun t y => (S t).X y i j)
      (fun t y => (S t).XU y i j - lie (S t).b (S t).X y i j) ∧
    R.V (fun t y => (S t).Y y i j) (fun t y => (S t).YV y i j)

def represents (A : NullFields) :=
  ∀ p ∈ R.closed ×ˢ patch, let B := S p.1
    B.g p.2 = A.g (pair p.1.1 p.1.2 p.2) ∧ B.b p.2 = A.b (pair p.1.1 p.1.2 p.2) ∧
    B.m p.2 = A.m (pair p.1.1 p.1.2 p.2)

def solves (A : NullFields) :=
  R.represents S A ∧ R.regular S ∧
  (∀ᵐ p ∂volume.restrict R.box, ((S p.1).L p.2).transpose = (S p.1).L p.2 ∧
    ((S p.1).N p.2).transpose = (S p.1).N p.2) ∧
  R.metricRows S ∧ R.torsionRows S ∧ R.opticalRows S

end Rectangle

def positiveRegion : Set Vec := {x | -1 ≤ x 0 ∧ x 0 < 0 ∧ 0 < x 1}

def regularExterior (F : Sky → NullFields) :=
  ∀ o, let A := F o
       ContinuousOn A.g positiveRegion ∧ ContinuousOn A.b positiveRegion ∧
       ContinuousOn A.m positiveRegion ∧ (∀ x ∈ positiveRegion, A.positive x) ∧
       ∀ R : Rectangle, ∃ S, R.solves S A

end Vacuum.Exterior
