module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The change of cut in an invariant meridian

Take t = −cos θ and R = 1 − t². Use the round metric dt²/R + R dφ²
and the conformal metric with logarithmic factor ϕ. The meridional
shift is Ra ∂t. All quantities below are scalar components at a cut.
The azimuthal shift drops out of (10) for an invariant displacement.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Meridian

def R (t : ℝ) : ℝ := 1 - t^2
def lap (t p p₁ : ℝ) : ℝ := R t * p₁ - 2*t*p

theorem radius_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ R t := by
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  unfold R
  nlinarith

theorem radius_deriv (t : ℝ) : HasDerivAt R (-2*t) t := by
  have h := ((hasDerivAt_id' t).fun_pow 2).const_sub 1
  unfold R
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, neg_mul] using! h

/-- Jet of the metric, meridional shift, expansion and torsion.
Subscript 1 indicates differentiation in t, and y is η_t. -/
structure Data where
  C : ℝ
  φ : ℝ
  φ₁ : ℝ
  a : ℝ
  a₁ : ℝ
  y : ℝ
  κ : ℝ

namespace Data

variable (g : Data) (t d p p₁ : ℝ)

/-- Meridional shift coefficient and derivative. -/
def P : ℝ := R t * g.a
def P₁ : ℝ := lap t g.a g.a₁
def D : ℝ := g.P₁ t + 2*g.P t*g.φ₁
def μ : ℝ := -2 + g.D t

/-- Meridional eigenvalue of the symmetric form −g + ℒ_B g/2
evaluated on a unit meridional vector. -/
def Y : ℝ := -1 + g.P₁ t + (t + R t*g.φ₁)*g.a

/-- Lapse factor h = 1+Bδ for a displacement with p = ∂t δ. -/
def h : ℝ := 1 + g.P t*p

/-- Component of k = dδ/h and its first derivative. -/
def K : ℝ := p/g.h t p
def K₁ : ℝ := (p₁ - g.P₁ t*p^2)/(g.h t p)^2

theorem K_deriv {a v : ℝ → ℝ} {t p₁ a₁ : ℝ}
    (ha : HasDerivAt a a₁ t) (hp : HasDerivAt v p₁ t)
    (hh : 1 + R t * a t * v t ≠ 0) :
    HasDerivAt (fun x ↦ v x / (1 + R x * a x * v x))
      ((p₁ - lap t (a t) a₁ * v t ^ 2) / (1 + R t * a t * v t)^2) t := by
  convert hp.div (((radius_deriv t).fun_mul ha).fun_mul hp |>.const_add 1) hh using 1
  unfold lap
  ring

/-- Equation (10) in height coordinates. The divergence and
contractions still appear as separate terms. -/
def changed : ℝ :=
  let k := g.K t p
  let k₁ := g.K₁ t p p₁
  exp (-2*d) * g.h t p * (g.C + exp (-2*g.φ) *
    (-2*lap t k k₁ - 4*g.y*R t*k
     + (g.μ t-2-4*g.κ)*R t*k^2 - 4*g.Y t*R t*k^2
     + 2*R t*k*(g.P t*k₁ + g.P₁ t*k)))

/-- After cancelling the differentiated shift, the Laplacian
term is exactly minus twice the derivative of Rp/h. -/
theorem changed_eq (hh : g.h t p ≠ 0) :
    g.changed t d p p₁ =
      exp (-2*d)*(g.h t p*g.C + exp (-2*g.φ)*
        (-2*(lap t p p₁ - g.a₁*(R t*p)^2)/(g.h t p)^2
         -4*g.y*R t*p - (g.D t + 4*g.κ)*R t*p^2/g.h t p)) := by
  simp only [changed, K, K₁, lap]
  field_simp
  unfold μ Y D h P P₁ lap
  ring

end Data

/-- Reduced expression in unit round meridional components.
Here Q = √R p, A = √R a, U = R a', T = √R η_t, W = Δδ. -/
def returned (C φ D κ d Q A U T W : ℝ) : ℝ :=
  let h := 1+A*Q
  exp (-2*d) * (h*C + exp (-2*φ) *
    (-2*(W-U*Q^2)/h^2 - 4*T*Q - (D+4*κ)*Q^2/h))

theorem changed_returned (g : Data) (t d p p₁ : ℝ) (ht : |t| ≤ 1) (hh : g.h t p ≠ 0) :
    g.changed t d p p₁ = returned g.C g.φ (g.D t) g.κ d
      (√(R t)*p) (√(R t)*g.a) (R t*g.a₁) (√(R t)*g.y) (lap t p p₁) := by
  have hu (x : ℝ) : (√(R t)*x) * (√(R t)*p) = R t*x*p := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (radius_nonneg ht), mul_assoc]
  have hq : (√(R t)*p)^2 = R t*p^2 := by
    rw [mul_pow, Real.sq_sqrt (radius_nonneg ht)]
  rw [g.changed_eq t d p p₁ hh]
  simp only [returned, hu, hq, Data.h, Data.P, mul_assoc (4:ℝ)]
  ring

end Vacuum.Fixed.Meridian
