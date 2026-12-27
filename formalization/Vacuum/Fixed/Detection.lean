module

public import Vacuum.Fixed.CutEnergy
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Pointwise closure of the actual displaced cut

On a sphere the height variable runs from −1 to 1. It suffices to
use the change-of-cut formula over the open positive half. Evenness
removes the equatorial boundary term and determines the other half.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Fixed.Meridian

/-- A meridional cut with its derivative and the needed background
coefficients in the conformal coordinate system of GC-027b. -/
structure Cut where
  d : ℝ → ℝ
  p : ℝ → ℝ
  p₁ : ℝ → ℝ
  data : ℝ → Data

namespace Cut

def regular (u : Cut) : Prop :=
  ContinuousOn u.d (Icc (-1) 1) ∧ ContinuousOn u.p (Icc (-1) 1) ∧
  (∀ t ∈ Ioo (-1) 1, HasDerivAt u.d (u.p t) t) ∧
  (∀ t ∈ Ioo (-1) 1, HasDerivAt u.p (u.p₁ t) t)

def invariant (u : Cut) : Prop := ∀ t, |t| ≤ 1 → u.d (-t) = u.d t

def controlled (u : Cut) (e : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 1, (u.data t).small e t (u.d t) (u.p t)

def expansion (u : Cut) (t : ℝ) : ℝ :=
  (u.data t).changed t (u.d t) (u.p t) (u.p₁ t)

/-- Use the genuine derivative at zero rather than imposing a
separate Neumann condition at the equator. -/
theorem equator {u : Cut} (h : u.regular) (hi : u.invariant) : u.p 0 = 0 := by
  have h₀ := h.2.2.1 0 (by norm_num)
  have hm := h₀.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have he : (u.d ∘ fun t ↦ -t) =ᶠ[𝓝 (0:ℝ)] u.d := by
    filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1 by norm_num)] with t ht
    exact hi t (abs_le.mpr ht)
  have hh : u.p 0 * -1 = u.p 0 := (hm.congr_of_eventuallyEq he.symm).unique h₀
  linarith

/-- The geometric cut test (12), assuming (10) and small
unit-component bounds. No Sobolev inequality is an input here. -/
theorem detect {u : Cut} {e : ℝ} (h : u.regular) (hi : u.invariant)
    (he : e ≤ 1/256) (hs : u.controlled e)
    (hm : ∀ t ∈ Ioo 0 1, u.expansion t = (u.data t).C) :
    ∀ t, |t| ≤ 1 → u.d t = 0 := by
  have hc : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by norm_num)
  have ho : Ioo (0:ℝ) 1 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo_left (by norm_num)
  have h₀ := (h.2.2.2 0 (by norm_num)).differentiableAt
  have hhalf := detect_half (p₁ := u.p₁) (h.1.mono hc) (h.2.1.mono hc) h₀
    (equator h hi) (fun t ht ↦ h.2.2.1 t (ho ht)) (fun t ht ↦ h.2.2.2 t (ho ht))
    (fun t ht ↦ Data.fixed_inequality (by rw [abs_of_pos ht.1]; exact ht.2.le)
      (hs t ht) he (hm t ht))
  intro t ht
  have ht' := hhalf |t| ⟨abs_nonneg _, ht⟩
  rcases le_total 0 t with hp | hn
  · rwa [abs_of_nonneg hp] at ht'
  · rwa [abs_of_nonpos hn, hi t ht] at ht'

end Cut
end Vacuum.Fixed.Meridian
