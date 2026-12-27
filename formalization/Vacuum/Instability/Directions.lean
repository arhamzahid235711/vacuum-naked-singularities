module

public import Vacuum.Instability.OpticalChart
public import Vacuum.Fixed.Seed

/-!
# The actual labels at the incoming front

The transition F goes from the conformal labels to directions at
the vertex. Its inverse is Θ. The traces in different charts are
related by differentiating this transition and transforming both
indices of the cut metric and the contravariant shift.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

abbrev AngleField := Sky → Label → Screen
abbrev AngularVector := Sky → Label → Label

structure Cut where
  g : AngleField
  b : AngularVector

def unchart (o ξ : Sky) : Label :=
  let v := o.reflect ξ.val
  ![2*v 1/(1+v 3),2*v 2/(1+v 3)]

def transition (F : Sky → Sky) (o p : Sky) := unchart p ∘ F ∘ skyChart o

def round (y : Label) : Screen := (4 / FlatCone.den y)^2 • (1 : Screen)
def rotate (y : Label) : Label := ![-y 1,y 0]

def angularClose (F : Sky → Sky) (n : ℕ) (d : ℝ) :=
  ∀ j y, y ∈ disk →
    let f := fun z => (F (skyChart (pole j) z)).val
    ContDiffAt ℝ n f y ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f - (pole j).sky) y‖ ≤ d

def pull (B A : Cut) (F : Sky → Sky) : Prop :=
  ∀ o p y, ∀ z, F (skyChart o y) = skyChart p z →
    let L := fderiv ℝ (transition F o p) y
    Function.Bijective L ∧ L (B.b o y) = A.b p z ∧
    ∀ v w, form (B.g o y) v w = form (A.g p z) (L v) (L w)

def Cut.valid (A : Cut) (n : ℕ) :=
  pull A A id ∧ ∀ o y, (A.g o y).PosDef ∧
    ContDiffAt ℝ n (A.g o) y ∧ ContDiffAt ℝ n (A.b o) y

structure Change (A B : Cut) (F : Sky ≃ₜ Sky) (n : ℕ) (d : ℝ) : Prop where
  chart : pull B A F
  forward : angularClose F n d
  inverse : angularClose F.symm n d

end Vacuum.Instability
