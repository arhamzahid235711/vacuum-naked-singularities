module

public import Vacuum.Fixed.SmoothData
public import Vacuum.Fixed.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The axial integral profile of GC-017a and GC-027

Write a for the cutoff as a function of height, extended by zero
outside the poles. The hypotheses use only its parity, positivity,
equatorial value, smoothness and pole neighborhoods. In this
normalization R β' = a, including at both poles.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace Vacuum.Fixed.Zonal
open Meridian

structure Cutoff (a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  nonneg : ∀ t ∈ heights, 0 ≤ a t
  even : ∀ t, a (-t) = a t
  equator : a 0 = 1
  poles : ∀ t, R t = 0 → a =ᶠ[𝓝 t] (fun _ => 0)

def integrand (a : ℝ → ℝ) (t : ℝ) := a t / R t
def beta (a : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, integrand a s
def seed (a : ℝ → ℝ) := smoothTwist (beta a)

namespace Cutoff
variable {a : ℝ → ℝ} (h : Cutoff a)
include h

theorem regular : ContDiff ℝ ∞ (integrand a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : R t = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h.poles t ht] with s hs
    simp only [integrand,hs,zero_div]
  have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  exact h.smooth.contDiffAt.div hr.contDiffAt ht

theorem derivative (t : ℝ) : HasDerivAt (beta a) (integrand a t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.regular.continuous.intervalIntegrable _ _)
    (h.regular.continuous.stronglyMeasurableAtFilter _ _) h.regular.continuous.continuousAt

theorem derivative_eq : deriv (beta a) = integrand a := funext fun _ => (h.derivative _).deriv

theorem normalization (t : ℝ) : R t * (seed a).b₁ t = a t := by
  change R t * deriv (beta a) t = _
  rw [h.derivative_eq,integrand]
  by_cases ht : R t = 0
  · rw [ht,zero_mul]
    exact (h.poles t ht).self_of_nhds.symm
  exact mul_div_cancel₀ _ ht

theorem beta_smooth : ContDiff ℝ ∞ (beta a) := by
  apply ContDiff.of_succ
  rw [contDiff_succ_iff_deriv,h.derivative_eq]
  exact ⟨fun x => (h.derivative x).differentiableAt,by simp,h.regular⟩

theorem beta_odd (t : ℝ) : beta a (-t) = -beta a t := by
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := t) (integrand a)
  have hi : (fun x => integrand a (-x)) = integrand a := by
    funext x; simp [integrand,h.even,R]
  rw [hi,neg_zero,intervalIntegral.integral_symm 0 (-t)] at he
  unfold beta
  linarith

theorem beta_pos (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 < beta a t := by
  apply intervalIntegral.integral_pos ht h.regular.continuous.continuousOn
  · intro s hs
    have hm : s ∈ heights := ⟨by linarith [hs.1],hs.2.trans ht'⟩
    exact div_nonneg (h.nonneg _ hm) (radius_nonneg (abs_le.mpr hm))
  exact ⟨0,left_mem_Icc.mpr ht.le,by norm_num [integrand,h.equator,R]⟩

theorem signed_height (t : ℝ) (ht : t ∈ heights) : 0 ≤ t * beta a t := by
  rcases lt_trichotomy t 0 with h₀|he|h₀
  · have hh := h.beta_pos (-t) (by linarith) (by linarith [ht.1])
    rw [h.beta_odd] at hh
    exact mul_nonneg_of_nonpos_of_nonpos h₀.le (by linarith)
  · rw [he,zero_mul]
  exact mul_nonneg h₀.le (h.beta_pos t h₀ ht.2).le

theorem target (k : ℕ) : ∃ v : Coeff, Target k v (seed a) :=
  smooth_target _ h.beta_smooth (fun t _ => by rw [neg_one_mul,h.beta_odd])

end Cutoff
end Vacuum.Fixed.Zonal
