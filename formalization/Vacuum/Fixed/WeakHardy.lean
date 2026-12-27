module

public import Vacuum.Fixed.ScalarCompact
import Mathlib.Tactic.Linarith

/-!
# Divided differences for a finite-order profile

The existence statement prescribes the value of the quotient
by its regular identity. The coefficient bound holds with the
original constant, including when the denominator vanishes.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {T : (ℝ → ℝ) → ℝ → ℝ} {m : ℕ} {f : ℝ → ℝ} {a : ℝ}

theorem Hardy.compact (h : Hardy T) (hm : 4 ≤ m) (he : Estimate (m+2) f a) :
    ∃ g, Estimate m g (4*a) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ t ∈ heights, Tendsto (fun n => T (sumModes f (Finset.range (σ n))) t) atTop (𝓝 (g t)) :=
  scalar_subseq hm fun _ => h.estimate (smooth_modes _ _) (mode_estimate he _)

theorem weak_D (hm : 4 ≤ m) (h : Estimate (m+2) f a) :
    ∃ g, Estimate m g (4*a) ∧ ∀ t ∈ strip, 2*t*g t = deriv f t := by
  obtain ⟨g,hg,σ,hs,ht⟩ := D_hardy.compact hm h
  refine ⟨g,hg,?_⟩
  intro t hw
  exact tendsto_nhds_unique_of_eventuallyEq ((ht t (Ioo_subset_Icc_self hw)).const_mul (2*t))
    ((mode_deriv_tendsto (by omega) h hw).comp hs.tendsto_atTop)
    (Eventually.of_forall fun _ => (smooth_modes _ _).identity t)

theorem weak_equator (hm : 4 ≤ m) (h : Estimate (m+2) f a) :
    ∃ g, Estimate m g (4*a) ∧ ∀ t ∈ heights, t^2*g t = f t-f 0 := by
  obtain ⟨g,hg,σ,hs,ht⟩ := equator_hardy.compact hm h
  refine ⟨g,hg,?_⟩
  intro t hw
  have hv (s) (hu : s ∈ heights) := (mode_tendsto (by omega) h hu).comp hs.tendsto_atTop
  exact tendsto_nhds_unique_of_eventuallyEq ((ht t hw).const_mul (t^2))
    ((hv t hw).sub (hv 0 (by norm_num [heights])))
    (Eventually.of_forall fun _ => (smooth_modes _ _).equator_id t)

theorem weak_pole (hm : 4 ≤ m) (h : Estimate (m+2) f a) :
    ∃ g, Estimate m g (4*a) ∧ ∀ t ∈ heights, R t*g t = f 1-f t := by
  obtain ⟨g,hg,σ,hs,ht⟩ := pole_hardy.compact hm h
  refine ⟨g,hg,?_⟩
  intro t hw
  have hv (s) (hu : s ∈ heights) := (mode_tendsto (by omega) h hu).comp hs.tendsto_atTop
  exact tendsto_nhds_unique_of_eventuallyEq ((ht t hw).const_mul (R t))
    ((hv 1 (by norm_num [heights])).sub (hv t hw))
    (Eventually.of_forall fun _ => (smooth_modes _ _).pole_id t)

end Vacuum.Fixed.Zonal.Change
