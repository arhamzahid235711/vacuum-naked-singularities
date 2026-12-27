module

public import Vacuum.Instability.Polar
public import Vacuum.Exterior.Front

/-!
# Two distinct prescriptions at the incoming characteristic

The first uses a measured pair of curls in the actual directions
of the marked tetrad. The second fixes the entire coexact part of
the shift in conformal labels. A supplied conformal realization is
tested by curl alone. No common fixed point is requested.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Exterior Fixed

def height (ξ : Sky) := -ξ.val 3
def zonal (f : ℝ → ℝ) (o : Sky) := f ∘ height ∘ skyChart o
def zonalRegular (f : ℝ → ℝ) (n : ℕ) :=
  ContinuousOn f Zonal.heights ∧ (∀ t ∈ Zonal.heights, f (-t) = f t) ∧
    ∀ o, ContDiff ℝ n (zonal f o)

def dualRound (X : Angular.One) (y : Label) : Label :=
  fun i => form (round y) (X y) (FlatCone.basis i)

def roundCurl (X : Angular.One) (y : Label) :=
  (FlatCone.den y/4)^2 * (Angular.dv (dualRound X) 0 1 y - Angular.dv (dualRound X) 1 0 y)

def conformalCut (A : Cut) (φ : Sky → ℝ) :=
  ∀ o y, A.g o y = Real.exp (2*φ (skyChart o y)) • round y

namespace Seed
variable (S : Seed)

def twist (εSR : ℝ) (y : Label) : Label :=
  (S.d*εSR * Zonal.beta S.a (height (skyChart north y))) • rotate y

def byCurl (A : Cut) (εSR : ℝ) :=
  (∃ φ, conformalCut A φ) ∧ roundCurl (A.b north) = roundCurl (S.twist εSR)

/-- Here the coexact correction and the constant in the gradient
potential vanish identically. The physical normalization W₀ = 1
is imposed on the auxiliary wedge. -/
def normalized (A : Cut) (κ εSR δ C : ℝ) (N : ℕ) : Prop :=
  let ε := S.d * εSR
  ∃ (φ f : ℝ → ℝ),
    zonalRegular φ N ∧ zonalRegular f (N+2) ∧
    Zonal.pair f (fun _ => 1) = 0 ∧
    conformalCut A (φ ∘ height) ∧
    (∀ y, A.b north y = S.twist εSR y + Angular.grad round (zonal f north) y) ∧
    (∀ o y, Front.scalarEquation (A.g o) (A.b o) κ y) ∧
    (0 < κ ∧ κ < 1/2) ∧
    ∃ p q, boundedModes N p (Zonal.moment φ) ∧ boundedModes (N+2) q (Zonal.moment f) ∧
      p + q ≤ C*ε^2 ∧ p + q ≤ ε^(2-δ)

end Seed
end Vacuum.Instability
