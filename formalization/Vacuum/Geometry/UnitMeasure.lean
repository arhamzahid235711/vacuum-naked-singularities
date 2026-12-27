module

public import Vacuum.Geometry.CollarSplit
import Mathlib.Tactic.Abel

/-!
After moving the outer part of each divergence to the opposite
square the total weight is bounded by one. Thus both the volume
energy and the mixed error estimates apply without angular losses.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Filter MeasureTheory Set Calc Shell

def blended (μ : Measure Vec) := portion μ + extra μ

theorem paired_range (x : Vec) : partition x + extraWeight x ≤ 1 := by
  by_cases h : x ∈ collar
  · rw [extraWeight,indicator_of_mem h,Function.comp_apply,outerWeight]
    by_cases hx : changeChart x ∈ unitSquareᶜ
    · rw [indicator_of_mem hx,partition_sum (collar_point h)]
    rw [indicator_of_notMem hx,add_zero]
    exact (partition_range x).2
  rw [extra_off h,add_zero]
  exact (partition_range x).2

theorem blended_le (μ : Measure Vec) : blended μ ≤ μ := by
  rw [blended,portion,extra,← withDensity_add_left partition_continuous.measurable.ennreal_ofReal]
  refine le_trans (withDensity_mono (g:=1) (Eventually.of_forall fun x => ?_))
    withDensity_one.le
  rw [Pi.add_apply,← ENNReal.ofReal_add (partition_range x).1 (extra_range x).1]
  exact ENNReal.ofReal_le_one.mpr (paired_range x)

theorem portion_blended (μ : Measure Vec) : portion μ ≤ blended μ := Measure.le_add_right le_rfl

theorem blended_split {μ : Measure Vec} {f : Vec → ℝ} (hi : Integrable f μ) :
    (∫ x, f x ∂portion μ) =
      (∫ x, f x ∂blended (μ.restrict unitSquare)) -
      (∫ x, extraWeight x * f x ∂μ) + (∫ x, outerWeight x * f x ∂μ) := by
  have h := hi.mono_measure (Measure.restrict_le_self (s:=unitSquare))
  rw [portion_split hi,blended,integral_add_measure
    (h.mono_measure (portion_le _)) (h.mono_measure (extra_le _)),extra_split]
  abel

theorem blended_lower {μ : Measure Vec} {f : Vec → ℝ} (hi : Integrable f μ)
    (hn : 0 ≤ᵐ[μ] f) (hs : ∀ᵐ x ∂μ, x ∈ unitSquare) :
    Real.smoothTransition (2/9) * (∫ x, f x ∂μ) ≤ ∫ x, f x ∂blended μ := by
  have hh := portion_lower hi hn
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hh
  exact hh.trans (integral_mono_measure (portion_blended _)
    (hn.filter_mono (ae_mono (blended_le _))) (hi.mono_measure (blended_le _)))

variable {M N : Lorentz} {E F : Tetrad} {r : Wedge} {a b : Vec} {n : ℕ}

theorem AngularPiece.blended_gauss (h : AngularPiece n M N E F r a b)
    (hs : b 0 ≤ 0 ∨ 0 ≤ a 0) (C : Cutoff) :
    (∫ x, M.divergence (hierarchy n C M E) x
      ∂blended ((M.volumeOn (r.strip a b)).restrict unitSquare)) +
    (∫ x, N.divergence (hierarchy n C N F) x
      ∂blended ((N.volumeOn (r.strip a b)).restrict unitSquare)) =
      timeNet r M (hierarchy n C M E) a b + timeNet r N (hierarchy n C N F) a b := by
  have he := h.swap outer_off extra_off (fun hx => other_extra hx) C
  have hf := h.swap extra_off outer_off
    (fun hx => by rw [extraWeight,indicator_of_mem hx,Function.comp_apply]) C
  rw [← h.gauss hs C,blended_split (h.front.hierarchy_integrable C),
    blended_split (h.back.hierarchy_integrable C),he,hf]
  abel

end Vacuum.Geometry.Spin.Spherical.Round
