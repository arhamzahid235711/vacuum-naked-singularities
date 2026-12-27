module

public import Vacuum.Fixed.AngularMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two conformal identities of GC-027c

The first curl differentiates the metric dual of the azimuthal
field. The second differentiates the a component of the divergence
of its deformation. Both are defined through derivatives on the
open meridian and continuous extension to both poles.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.Zonal
open Meridian

/-- Invariant one-form with azimuthal component a, and positive
area density w. Its curl is given by ∂t a = w c. -/
def Curl (w a c : ℝ → ℝ) : Prop :=
  ∀ t ∈ strip, HasDerivAt a (w t * c t) t

theorem Curl.unique {w a c d : ℝ → ℝ} (hc : Curl w a c) (hd : Curl w a d)
    (hw : ∀ t ∈ strip, 0 < w t) (h : ContinuousOn c heights) (k : ContinuousOn d heights) :
    EqOn c d heights := by
  apply strip_dense h k
  exact fun t ht => mul_left_cancel₀ (hw t ht).ne' ((hc t ht).unique (hd t ht))

namespace Profile
variable (g : Profile) (z : Twist)

def dual (t : ℝ) := (g.metric t).G * z.b t
def divS (t : ℝ) := (g.metric t).divS (z.b₁ t) (z.b₂ t)
def A (t : ℝ) := z.A t + 2*g.φ₁ t*R t*z.b t
def B (t : ℝ) := exp (-2*g.φ t) *
    (z.B t + 2*g.φ₂ t*R t^2*z.b₁ t + 2*g.φ₁ t*z.D t)

def Even := Invariant g.φ

namespace Regular
variable {g : Profile} {z : Twist} (h : g.Regular) (k : z.Regular)
include h k

theorem a_cont : ContinuousOn (g.A z) heights := by
  have h₀ := k.val
  have ha := k.a_cont
  have hr := radius_cont
  have h₁ := h.one
  unfold A
  fun_prop

theorem b_cont : ContinuousOn (g.B z) heights := by
  have h₀ := k.one
  have hk := k.two
  have hb := k.b_cont
  have hr := radius_cont
  have hf := h.val
  have h₁ := h.one
  have h₂ := h.two
  unfold B Twist.D
  fun_prop

theorem first : Curl g.w (g.dual z) (g.A z) := by
  intro t ht
  convert (h.metric_G t ht).fun_mul (k.d₀ t ht) using 1
  · rfl
  dsimp [A,Twist.A,metric]
  ring

theorem second : Curl g.w (g.divS z) (g.B z) := by
  intro t ht
  have he : g.divS z =ᶠ[𝓝 t] g.D z :=
    eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hx => g.divergence z hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hm := (k.deformation t ht).fun_add
    (((h.d₁ t ht).const_mul 2).fun_mul (k.divergence t ht))
  have hh : g.D z = fun x => z.D x + 2*g.φ₁ x*(R x^2*z.b₁ x) := by
    funext x; unfold D; ring
  rw [hh]
  convert hm using 1
  rw [w,B,neg_mul,Real.exp_neg,← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _)]
  ring

/-- A direct flux form will also apply on an angular chart with
a mixed meridional and azimuthal component. -/
theorem div_flux : Curl g.w (fun x => g.w x * (R x^2*z.b₁ x)) (g.D z) := by
  intro t ht
  convert (h.weight t ht).fun_mul (k.divergence t ht) using 1
  unfold D
  ring

theorem even (hg : g.Even) (hz : z.Odd) : Invariant (g.A z) ∧ Invariant (g.B z) := by
  have h₀ : Reflects 1 g.φ := fun x hx => by rw [one_mul,hg x hx]
  have h₁ := h₀.derivative h.one h.d₀
  have h₂ := h₁.derivative h.two h.d₁
  have k₀ : Reflects (-1) z.b := hz
  have k₁ := k₀.derivative k.one k.d₀
  have k₂ := k₁.derivative k.two k.d₁
  obtain ⟨ha,hb⟩ := k.even hz
  constructor
  · intro x hx
    rw [A,A,ha x hx,h₁ x hx,k₀ x hx]
    unfold R
    ring
  intro x hx
  rw [B,B,hg x hx,hb x hx,h₁ x hx,h₂ x hx,Twist.D,Twist.D,k₁ x hx,k₂ x hx]
  unfold R
  ring

end Regular
end Profile
end Vacuum.Fixed.Zonal
