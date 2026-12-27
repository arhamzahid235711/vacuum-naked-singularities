module

public import Vacuum.Instability.Affine

/-!
# Global and strong convergence on one family

The two fixed stereographic frames cover the whole sky. In each
chart the metric and shear are taken from the appropriate attached
spacetime. Extensions to the endpoints have to be differentiable.
The square test instead uses a single joint round measure.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global

open Optical Band
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def south : Sky :=
  ⟨![1,0,0,-1],rfl, by norm_num [minkowski_eq_mink,mink]⟩

def pole (j : Bool) := if j then north else south
def disk : Set Label := Metric.closedBall 0 2

def roundArea : Measure Sky :=
  Measure.map (skyChart north) ((volume : Measure Label).withDensity
    fun y => ENNReal.ofReal ((4/FlatCone.den y)^2))

def markedVolume : Measure (ℝ × Sky) := volume.prod roundArea

def Cone.profiles (M : Cone) (o : Sky) (g : Pars → Profile) (S : Pars → Screen) : Prop :=
  (∀ y ∈ disk, ∀ t : ℝ, 0 < t →
    let G := M.data o t y
    g (compact t,y) = ((t^2)⁻¹ • G, conformal G, area G / t) ∧
    S (compact t,y) = cutShear (fun s => M.data o s y) t) ∧
  (∀ z ∈ cylinder disk, ContDiffAt ℝ 1 g z) ∧ ContinuousOn S (cylinder disk)

variable (M : Cone) (P : ℝ → Cone)

/-- Partial derivatives here are those of the components in smooth
round orthonormal frames on two compact charts. -/
def strongLimit (σ : ℝ) : Prop :=
  ∀ j : Bool, ∃ (g : Pars → Profile) (G : ℝ → Pars → Profile)
      (s : Pars → Screen) (S : ℝ → Pars → Screen),
    M.profiles (pole j) g s ∧
    (∀ᶠ a in small, (P a).profiles (pole j) (G a) (S a) ∧
      ∀ z ∈ cylinder disk, ContDiffAt ℝ 2 (G a) z) ∧
    ∀ β p : ℝ, 0 < β → β < σ → 1 ≤ p → p < 1/(1-σ) →
      StrongTwo small volume disk β p G g ∧ StrongHolder small (cylinder disk) β S s

def slopeLimit (r : ℝ) : Prop :=
  ∃ (A : Sky → ℝ) (B : ℝ → Sky → ℝ),
    M.tail A ∧ (∀ a ∈ Ioo 0 r, (P a).tail (B a)) ∧
    TendstoUniformly B A small ∧ ∃ m > (0:ℝ), ∀ a ∈ Ioo 0 r, ∀ ξ,
      m ≤ B a ξ ∧ ∀ t : ℝ, 0 ≤ t → m ≤ (P a).slope ξ t

def Cone.d2 (N : Cone) (p : ℝ × Sky) :=
  sdiff (sdiff (conformal ∘ N.cut p.2)) p.1

def separation (r : ℝ) (Λ : Sky → ℝ) : Prop :=
  ∀ K : Set (ℝ × Sky), IsCompact K → (∀ p ∈ K, 0 < p.1) →
    (∀ ξ, (Λ ξ,ξ) ∈ interior K) →
    ¬ IntegrableOn (fun p => ‖M.tidal p‖^2) K markedVolume ∧
    ¬ IntegrableOn (fun p => ‖M.d2 p‖^2) K markedVolume ∧
    (∀ N : Cone, N.smooth → ∃ p ∈ K, M.cut p.2 p.1 ≠ N.cut p.2 p.1) ∧
    (∀ a ∈ Ioo 0 r, IntegrableOn (fun p => ‖(P a).tidal p‖^2) K markedVolume) ∧
    Tendsto (fun a => ∫ p in K, ‖(P a).tidal p‖^2 ∂markedVolume) small atTop

end Vacuum.Instability
