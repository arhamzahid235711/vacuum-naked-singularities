module

public import Vacuum.Global.ReferenceMaximal
public import Vacuum.Global.JoinedFuture
public import Vacuum.Global.AmbientGeodesic
public import Vacuum.Geometry.WeakCurvature

/-!
# Spacetime quantifiers in the marked approximation problem

All chart transitions are time-oriented isometries in the sense of
IsometryJet. The full causal relation is defined by locally Lipschitz
curves, not by the smaller class of curves used in the exit argument.
Weak vacuum is tested on the Ricci contraction only. Absolute
continuity of the entire Riemann tensor is a separate assertion.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Vacuum.Instability
open Geometry Global

structure Interior where
  X : Type
  I : Type
  [top : TopologicalSpace X]
  [separated : T2Space X]
  [countable : SecondCountableTopology X]
  [connected : ConnectedSpace X]
  atlas : Ambient X I

attribute [instance] Interior.top Interior.separated Interior.countable Interior.connected

namespace Interior
variable (M : Interior)

def causal (U : Set ℝ) (γ : ℝ → M.X) : Prop :=
  ContinuousOn γ U ∧ ∀ i,
    let f := M.atlas.base i ∘ γ
    let W := U ∩ γ ⁻¹' (M.atlas.base i).source
    LocallyLipschitzOn W f ∧
    ∀ᵐ t ∂volume.restrict W,
      let g := (M.atlas.data i).g (f t)
      let v := deriv f t
      DifferentiableAt ℝ f t ∧ g v v ≤ 0 ∧ g ((M.atlas.data i).T (f t)) v ≤ 0

def precedes (x y : M.X) : Prop :=
  ∃ γ, M.causal (Icc 0 1) γ ∧ γ 0 = x ∧ γ 1 = y

def globallyHyperbolic : Prop :=
  (∀ x y, M.precedes x y → M.precedes y x → x = y) ∧
  ∀ x y, IsCompact {z | M.precedes x z ∧ M.precedes z y}

def vacuum : Prop :=
  ∀ i (b c : Vec) (ψ : Vec → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (M.atlas.base i).target →
    let G := (M.atlas.data i).Γ
    (∑ j : Fin 4, ∫ x : Vec, - G x b c j * D (axis j) ψ x +
      G x (axis j) c j * D b ψ x + Lorentz.quadraticTerm G (axis j) b c j x * ψ x) = 0

def noImpulse : Prop :=
  ∀ i (K : Set Vec), IsCompact K → K ⊆ (M.atlas.base i).target →
    ∀ (a b c : Vec) (j : Fin 4), ∃ r,
      Lorentz.IsCurvatureComponent K (M.atlas.data i).Γ a b c j r

def nullComplete : Prop :=
  ∀ i x v, x ∈ (M.atlas.base i).target → (M.atlas.data i).null x v →
    ∃ γ : ℝ → M.X, M.atlas.OpenGeodesic (Ioi 0) γ ∧
      γ 0 = (M.atlas.base i).symm x ∧ ContinuousWithinAt γ (Ici 0) 0 ∧
      HasDerivWithinAt (M.atlas.base i ∘ γ) v (Ici 0) 0 ∧
      Tendsto (deriv (M.atlas.base i ∘ γ)) (𝓝[>] (0:ℝ)) (𝓝 v)

end Interior
end Vacuum.Instability
