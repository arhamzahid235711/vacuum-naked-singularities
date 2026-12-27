module

public import Vacuum.Fixed.Reparam
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation with respect to squared height

If f is even, its derivative divided by twice the height extends
smoothly across the equator. Averaging f'' gives an explicit formula
with no singular quotient.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change

structure Test (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  even : Invariant f

def D (f : ℝ → ℝ) (t : ℝ) := (∫ s in (0:ℝ)..1, deriv (deriv f) (s*t)) / 2

variable {f : ℝ → ℝ} {k : ℕ}
namespace Test
variable (h : Test f)
include h

theorem diff₁ : Reflects (-1) (deriv f) := by
  have h₀ : Reflects 1 f := fun t ht => by rw [one_mul,h.even t ht]
  exact h₀.derivative (smooth_deriv h.smooth).continuous.continuousOn
    (fun _ _ => smooth_d h.smooth _)

theorem diff₂ : Invariant (deriv (deriv f)) := by
  have hd := smooth_deriv h.smooth
  have he := h.diff₁.derivative (smooth_deriv hd).continuous.continuousOn (fun _ _ => smooth_d hd _)
  intro t ht
  rw [he t ht,neg_neg,one_mul]

theorem derivative : Test (D f) := by
  constructor
  · have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (deriv f) (p.2*p.1)) :=
      (smooth_deriv (smooth_deriv h.smooth)).comp (contDiff_snd.mul contDiff_fst)
    exact (hc.parametric_intervalIntegral (a := 0) (b := 1)
      (μ := MeasureTheory.volume)).div_const _
  intro t ht
  unfold D
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  have hw : |s*t| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left ht hs.1).trans (by simpa using hs.2)
  dsimp only
  rw [mul_neg,h.diff₂ _ hw]

theorem identity (t : ℝ) : 2*t*D f t = deriv f t := by
  have hd := smooth_deriv h.smooth
  have hz : deriv f 0 = 0 := by
    have he := h.diff₁ 0 (by norm_num)
    rw [neg_zero] at he
    linarith
  have hc : Continuous (fun s => deriv (deriv f) (s*t)) :=
    (smooth_deriv hd).continuous.comp (continuous_id.mul continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => deriv f (s*t)) (f' := fun s => deriv (deriv f) (s*t)*t)
    (fun s _ => (smooth_d hd _).comp s (by simpa using (hasDerivAt_id' s).mul_const t))
    ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const,zero_mul,one_mul,hz,sub_zero] at he
  unfold D
  linarith

theorem along_uniform (k : ℕ) : Uniform (along k f) := by
  obtain ⟨A,ha,h₁⟩ := bounded (h.smooth.continuous.continuousOn (s := heights))
  obtain ⟨B,hb,h₂⟩ := bounded ((smooth_deriv h.smooth).continuous.continuousOn (s := heights))
  refine ⟨fun a => h.smooth.continuous.comp_continuousOn a.cont,
    ⟨A,ha,fun a t ht => h₁ _ (a.maps ht)⟩,B,hb,?_⟩
  intro a t ht
  have hu := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (smooth_d h.smooth x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact h₂ _ hx) ht (a.maps ht)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (a.motion t ht) hb)

theorem along_even (k : ℕ) : Change.even (along k f) := by
  intro a t ht
  rw [along,along,a.odd t ht,neg_one_mul,h.even _ (abs_le.mpr (a.maps (abs_le.mp ht)))]

end Test
end Vacuum.Fixed.Zonal.Change
