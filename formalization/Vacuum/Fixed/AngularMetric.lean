module

public import Vacuum.Fixed.Parity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The azimuthal divergence of the deformation

Use t = −cos θ, a = ψ as the angular coordinates. For a diagonal
metric E dt² + G da² depending only on t, the only connections
needed in the a component of the divergence are Γᵗ_tt, Γᵃ_ta and
Γᵗ_aa. Keeping both contractions distinguishes divergence of a
two-tensor from differentiation of a scalar component.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

/-- Values E, G and derivatives with respect to height. -/
structure AngularMetric where
  E : ℝ
  G : ℝ
  E₁ : ℝ
  G₁ : ℝ

namespace AngularMetric
variable (g : AngularMetric)

def density := √(g.E * g.G)

def Γttt := g.E₁ / (2*g.E)
def Γata := g.G₁ / (2*g.G)
def Γtaa := -g.G₁ / (2*g.E)

/-- Mixed component of ℒ_X g − (div X)g for X = P ∂t + b ∂a.
The off-diagonal metric and ∂a P vanish. -/
def mixed (b₁ : ℝ) := g.G * b₁

/-- The invariant a component of ∇ⁱS_{ia}. Only S_{ta} and
∂t S_{ta} enter, with neither diagonal component required. -/
def divergence (S S₁ : ℝ) :=
  (S₁ - g.Γttt*S - g.Γata*S)/g.E - 2*g.Γtaa*S/g.G

/-- ∂t of the mixed component, with b₁ and b₂ the first two derivatives of b. -/
def mixed₁ (b₁ b₂ : ℝ) := g.G₁*b₁ + g.G*b₂

def divS (b₁ b₂ : ℝ) := g.divergence (g.mixed b₁) (g.mixed₁ b₁ b₂)

end AngularMetric

/-- Conformal logarithm and derivatives. -/
structure Profile where
  φ : ℝ → ℝ
  φ₁ : ℝ → ℝ
  φ₂ : ℝ → ℝ

namespace Profile
variable (g : Profile)

structure Regular : Prop where
  val : ContinuousOn g.φ heights
  one : ContinuousOn g.φ₁ heights
  two : ContinuousOn g.φ₂ heights
  d₀ : ∀ t ∈ strip, HasDerivAt g.φ (g.φ₁ t) t
  d₁ : ∀ t ∈ strip, HasDerivAt g.φ₁ (g.φ₂ t) t

def w (t : ℝ) := exp (2*g.φ t)
def metric (t : ℝ) : AngularMetric where
  E := g.w t / R t
  G := g.w t * R t
  E₁ := g.w t / R t * (2*g.φ₁ t + 2*t/R t)
  G₁ := g.w t * (2*g.φ₁ t*R t - 2*t)

theorem w_pos (t : ℝ) : 0 < g.w t := exp_pos _

theorem positive {t : ℝ} (ht : t ∈ strip) : 0 < (g.metric t).E ∧ 0 < (g.metric t).G :=
  ⟨div_pos (g.w_pos t) (radius_pos ht),mul_pos (g.w_pos t) (radius_pos ht)⟩

theorem area {t : ℝ} (ht : t ∈ strip) : (g.metric t).density = g.w t := by
  have hr := radius_pos ht
  have he : (g.metric t).E * (g.metric t).G = g.w t^2 := by
    dsimp [metric]
    field_simp
  rw [AngularMetric.density,he,Real.sqrt_sq (g.w_pos t).le]

theorem connection {t : ℝ} (ht : t ∈ strip) :
    (g.metric t).Γttt = g.φ₁ t + t/R t ∧
    (g.metric t).Γata = g.φ₁ t - t/R t ∧
    (g.metric t).Γtaa = t*R t - g.φ₁ t * R t^2 := by
  have hr := radius_pos ht
  have he := g.w_pos t
  dsimp [metric,AngularMetric.Γttt,AngularMetric.Γata,AngularMetric.Γtaa]
  constructor
  · field_simp
  constructor <;> field_simp
  ring

/-- The component used by the second curl. -/
def D (z : Twist) (t : ℝ) := z.D t + 2*g.φ₁ t*R t^2*z.b₁ t

theorem divergence (z : Twist) {t : ℝ} (ht : t ∈ strip) :
    (g.metric t).divS (z.b₁ t) (z.b₂ t) = g.D z t := by
  obtain ⟨ha,hb,hc⟩ := g.connection ht
  rw [AngularMetric.divS,AngularMetric.divergence,ha,hb,hc]
  have hr := radius_pos ht
  have he := g.w_pos t
  dsimp [AngularMetric.mixed,AngularMetric.mixed₁,metric,D,Twist.D]
  field_simp
  ring

namespace Regular
variable {g : Profile} (h : g.Regular)
include h

theorem weight (t) (ht : t ∈ strip) : HasDerivAt g.w (g.w t*(2*g.φ₁ t)) t :=
  ((h.d₀ t ht).const_mul 2).exp

theorem metric_E (t) (ht : t ∈ strip) :
    HasDerivAt (fun x => (g.metric x).E) (g.metric t).E₁ t := by
  have hr := radius_pos ht
  convert (h.weight t ht).div (radius_deriv t) hr.ne' using 1
  · rfl
  dsimp [metric]
  field_simp
  ring

theorem metric_G (t) (ht : t ∈ strip) :
    HasDerivAt (fun x => (g.metric x).G) (g.metric t).G₁ t := by
  convert (h.weight t ht).fun_mul (radius_deriv t) using 1
  · rfl
  dsimp [metric]
  ring

theorem mixed {z : Twist} (hz : z.Regular) (t) (ht : t ∈ strip) :
    HasDerivAt (fun x => (g.metric x).mixed (z.b₁ x))
      ((g.metric t).mixed₁ (z.b₁ t) (z.b₂ t)) t :=
  (h.metric_G t ht).fun_mul (hz.d₁ t ht)

end Regular
end Profile
end Vacuum.Fixed.Zonal
