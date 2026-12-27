module

public import Vacuum.Instability.Prescription

/-!
# A supplied homogeneous vacuum interior

The coordinate domains are open and include the entire intermediate
ratio. A supplied solution is not assumed regular at the centre or
extended across the incoming characteristic. The vacuum equation is
imposed on the actual four-metric in these coordinates.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

abbrev Fields := Sky → NullFields

def values (A : Fields) (u v : ℝ) : Cut where
  g o y := (A o).g (pair u v y)
  b o y := (A o).b (pair u v y)

def lapseSq (A : Fields) (u v : ℝ) (o : Sky) (y : Label) :=
  (A o).m (pair u v y)

def geometrical (A : Fields) (u v : ℝ) : Prop :=
  pull (values A u v) (values A u v) id ∧
  ∀ o y, lapseSq A u v o y = lapseSq A u v (skyChart o y) 0

def vacuumPatch (A : NullFields) (U : Set Vec) :=
  ∃ M : Lorentz, M.domain = U ∧ M.IsVacuum ∧
    ∀ x ∈ U, A.positive x ∧ ∀ v w, M.g x v w = A.value x v w

def negative : Set Vec := {x | x 0 < x 1 ∧ x 1 < 0}

def scaling (A : Fields) :=
  ∀ u v : ℝ, u < v → v < 0 → ∀ d : ℝ, 0 < d → ∀ o y,
    lapseSq A (d*u) (d*v) o y = lapseSq A u v o y ∧
    (values A (d*u) (d*v)).g o y = d^2 • (values A u v).g o y ∧
    d • (values A (d*u) (d*v)).b o y = (values A u v).b o y

structure InteriorInput where
  A : Fields
  κ : ℝ
  trace : Cut
  spherical : ℝ → ℝ

namespace InteriorInput
variable (I : InteriorInput)

def g (o : Sky) (v : ℝ) := (values I.A (-1) v).g o
def b (o : Sky) (v : ℝ) := (values I.A (-1) v).b o
def m (o : Sky) (v : ℝ) := lapseSq I.A (-1) v o
def logΩ (o : Sky) (v : ℝ) (y : Label) := Real.log (I.m o v y)/2
def h (o : Sky) (v : ℝ) (y : Label) := I.logΩ o v y - I.spherical v
def advected (o : Sky) (v : ℝ) (y : Label) :=
  -v * deriv (fun w => I.h o w y) v - Exterior.Angular.act (I.b o v) (I.h o v) y

def classicallyVacuum : Prop :=
  scaling I.A ∧ (∀ o, vacuumPatch (I.A o) negative) ∧
  (∀ u v : ℝ, u < v → v < 0 → geometrical I.A u v) ∧
  ∀ o y, Tendsto (fun v => I.g o v y) (𝓝[<] 0) (𝓝 (I.trace.g o y)) ∧
    Tendsto (fun v => I.b o v y) (𝓝[<] 0) (𝓝 (I.trace.b o y))

def split : Prop :=
  ∀ v ∈ Ioo (-1:ℝ) 0, DifferentiableAt ℝ I.spherical v ∧
  Integrable (fun ξ => I.advected ξ v 0) roundArea ∧
  (∫ ξ, I.advected ξ v 0 ∂roundArea) = 0

end InteriorInput
end Vacuum.Instability
