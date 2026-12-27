module

public import Vacuum.Geometry.ConormalBudget
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A one dimensional estimate for each of the scaled variables of
UE-002. Both the angular intervals and the doubled v interval
have length at least one. The derivative bound allows the sum
of the two conormal directions at fixed u/v.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Complex

variable {a b t r : ℝ} {f g : ℝ → ℂ} {Y : ℝ → ℝ}

theorem norm_derivative_cost (hf : ‖f t‖^2 ≤ Y t) (hg : ‖g t‖^2 ≤ 4*Y t) :
    ‖2 * inner ℝ (f t) (g t)‖ ≤ 5*Y t := by
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by linarith only [hf,hg,sq_nonneg (‖f t‖-‖g t‖)])

theorem square_move (hr : r ∈ Icc a b) (ht : t ∈ Icc a b)
    (hd : ∀ u ∈ Icc a b, HasDerivAt f (g u) u) (hc : ContinuousOn g (Icc a b))
    (hi : IntegrableOn Y (Icc a b)) (hf : ∀ u ∈ Icc a b, ‖f u‖^2 ≤ Y u)
    (hg : ∀ u ∈ Icc a b, ‖g u‖^2 ≤ 4*Y u) :
    ‖f t‖^2 ≤ Y r + 5*(∫ u in Icc a b, Y u) := by
  let G (u : ℝ) := 2 * inner ℝ (f u) (g u)
  have hF : ContinuousOn f (Icc a b) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hG : ContinuousOn G (Icc a b) := continuousOn_const.mul (hF.inner hc)
  have hs := uIcc_subset_Icc hr ht
  have he : ∫ u in r..t, G u = ‖f t‖^2 - ‖f r‖^2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => (hd u (hs hu)).norm_sq) (hG.mono hs).intervalIntegrable
  have hu : IntegrableOn G (Icc a b) := hG.integrableOn_compact isCompact_Icc
  have hh : ‖f t‖^2 - ‖f r‖^2 ≤ ∫ u in Icc a b, 5*Y u := by
    rw [← he]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    apply (integral_mono_measure (Measure.restrict_mono
      (uIoc_subset_uIcc.trans hs) le_rfl) (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        hu.norm).trans
    exact setIntegral_mono_on hu.norm (hi.const_mul _) measurableSet_Icc
      fun u h => norm_derivative_cost (hf u h) (hg u h)
  rw [integral_const_mul] at hh
  linarith only [hh,hf r hr]

theorem interval_sobolev (hlen : 1 ≤ b-a) (ht : t ∈ Icc a b)
    (hd : ∀ u ∈ Icc a b, HasDerivAt f (g u) u) (hc : ContinuousOn g (Icc a b))
    (hi : IntegrableOn Y (Icc a b)) (hf : ∀ u ∈ Icc a b, ‖f u‖^2 ≤ Y u)
    (hg : ∀ u ∈ Icc a b, ‖g u‖^2 ≤ 4*Y u) :
    normSq (f t) ≤ 6*(∫ u in Icc a b, Y u) := by
  let m := ∫ u in Icc a b, Y u
  let D := ‖f t‖^2 - 5*m
  have he : ∀ r ∈ Icc a b, D ≤ Y r := fun r hr =>
    sub_le_iff_le_add.mpr (square_move hr ht hd hc hi hf hg)
  have hh := setIntegral_mono_on (integrableOn_const (s:=Icc a b)
    (by simp : volume (Icc a b) ≠ ⊤)) hi measurableSet_Icc he
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul] at hh
  have hm : 0 ≤ m := setIntegral_nonneg measurableSet_Icc
    (fun r hr => (sq_nonneg _).trans (hf r hr))
  have hw := hlen.trans (le_max_left (b-a) 0)
  have hD : D ≤ m := by
    by_cases hp : 0 ≤ D
    · exact (le_mul_of_one_le_left hp hw).trans hh
    exact (le_of_not_ge hp).trans hm
  rw [normSq_eq_norm_sq]
  unfold D m at hD
  linarith only [hD]

end Vacuum.Geometry.Spin.Spherical.Calc
