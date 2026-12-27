module

public import Vacuum.Instability.Sheets

/-!
# Parametrizing the prescribed marked cone before repair

In these definitions a design consists only of marked characteristic
data and a clock. No future spacetime is part of it. The negative
part and the whole retained positive sheet are tested pointwise
against the actual interior and the auxiliary solution.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def rStar (a : ℝ) := a^2
def upper (a : ℝ) := 3/rStar a + 4

structure Design where
  G : Sky → ℝ → Label → Screen
  clock : ℝ → Sky → ℝ

namespace Design
variable (D : Design)

def metric (o : Sky) (s : ℝ) (y : Label) :=
  (4 / FlatCone.den y)^2 • D.G o s y

def ρ (o : Sky) (p : Pars) := area (D.G o p.1 p.2)
def c (o : Sky) (p : Pars) := conformal (D.G o p.1 p.2)
def V (s : ℝ) (ξ : Sky) := Function.invFunOn (fun v => D.clock v ξ) (Ici (-1:ℝ)) s
def Λ (ξ : Sky) := D.clock 0 ξ

def valid : Prop :=
  (∀ s > (0:ℝ), pull ⟨fun o => D.metric o s,0⟩ ⟨fun o => D.metric o s,0⟩ id ∧
    ∀ o y, (D.G o s y).PosDef) ∧
  ∀ ξ, D.clock (-1) ξ = 0 ∧ ContinuousOn (fun v => D.clock v ξ) (Ici (-1)) ∧
    StrictMonoOn (fun v => D.clock v ξ) (Ici (-1)) ∧
    Tendsto (fun v => D.clock v ξ) atTop atTop

def earlier (I : InteriorInput) (W : Auxiliary) (a : ℝ) :=
  let r := rStar a
  (∀ v ∈ Ioo (-1:ℝ) 0, ∀ o y,
    D.metric o (D.clock v (skyChart o y)) y = I.g o v y ∧
    HasDerivAt (fun t => D.clock t (skyChart o y)) (I.m o v y) v) ∧
  (∀ v ∈ Ioc 0 a, ∀ o y,
    r^2 • D.metric o (D.clock (v/r) (skyChart o y)) y = Sheet.metric W.A o (-r) v y ∧
    HasDerivAt (fun t => D.clock t (skyChart o y)) (lapseSq W.A (-r) v o y) (v/r)) ∧
  (∀ o y, D.metric o (D.Λ (skyChart o y)) y = I.trace.g o y)

def realized (M : Cone) (P : Product M) :=
  (∀ v ≥ (-1:ℝ), ∀ ξ, P.clock (-1) v ξ = D.clock v ξ) ∧
    ∀ t > (0:ℝ), ∀ o y, M.data o t y = D.G o t y

end Design
end Vacuum.Instability
