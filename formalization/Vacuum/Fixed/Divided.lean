module

public import Vacuum.Fixed.LabelSolutions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divided differences of a smooth even profile

The integrals define the smooth values at the equator and both
poles. Evenness is required only on the closed meridian.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change
open Meridian

def divided (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..1, deriv f (b+s*(t-b))

def equator (f : ℝ → ℝ) := divided 0 (divided 0 f)
def pole (f : ℝ → ℝ) := divided (-1) (divided 1 f)

variable {f g : ℝ → ℝ}

theorem divided_smooth (b : ℝ) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divided b f) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv f (b+p.2*(p.1-b))) :=
    (smooth_deriv h).comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  exact hc.parametric_intervalIntegral (a := 0) (b := 1) (μ := MeasureTheory.volume)

theorem divided_id (h : ContDiff ℝ ∞ f) (b t : ℝ) : (t-b)*divided b f t = f t-f b := by
  have hc : Continuous (fun s => deriv f (b+s*(t-b))) :=
    (smooth_deriv h).continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => f (b+s*(t-b))) (f' := fun s => deriv f (b+s*(t-b))*(t-b))
    (fun s _ => (smooth_d h _).comp s
      (by simpa using ((hasDerivAt_id' s).mul_const (t-b)).const_add b))
    ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const,one_mul,zero_mul,add_zero,add_sub_cancel] at he
  exact (mul_comm _ _).trans he

theorem eq_off {b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, x ≠ b → f x = g x) : f = g := by
  have he : EqOn f g {b}ᶜ := fun {_} hx => h _ hx
  exact funext fun t => he.closure hf hg ((dense_compl_singleton b) t)

namespace Test
variable (h : Test f)
include h

theorem zero_slope : deriv f 0 = 0 := by
  have he := h.diff₁ 0 (by norm_num)
  rw [neg_zero] at he
  linarith

theorem equator_id (t : ℝ) : t^2*equator f t = f t-f 0 := by
  have hz : divided 0 f 0 = 0 := by simp [divided,h.zero_slope]
  have he := divided_id (divided_smooth 0 h.smooth) 0 t
  rw [sub_zero,hz,sub_zero] at he
  rw [equator,sq,mul_assoc,he]
  simpa using divided_id h.smooth 0 t

theorem pole_id (t : ℝ) : R t*pole f t = f 1-f t := by
  have hz : divided 1 f (-1) = 0 := by
    have he := divided_id h.smooth 1 (-1)
    rw [h.even 1 (by norm_num)] at he
    linarith
  have he := divided_id (divided_smooth 1 h.smooth) (-1) t
  rw [hz,sub_zero] at he
  rw [pole,show R t = -(t-1)*(t- -1) by unfold R; ring,mul_assoc,he,
    neg_mul,divided_id h.smooth]
  ring

theorem equator_test : Test (equator f) := by
  refine ⟨divided_smooth 0 (divided_smooth 0 h.smooth),?_⟩
  intro t ht
  by_cases hz : t = 0
  · rw [hz,neg_zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [h.equator_id,← neg_sq,h.equator_id,h.even _ ht]

theorem pole_test : Test (pole f) := by
  have hs := divided_smooth (-1) (divided_smooth 1 h.smooth)
  refine ⟨hs,?_⟩
  have he : EqOn (fun t => pole f (-t)) (pole f) heights := by
    refine strip_dense (hs.continuous.comp continuous_neg).continuousOn
      hs.continuous.continuousOn ?_
    intro t ht
    apply mul_left_cancel₀ (radius_pos ht).ne'
    dsimp only
    rw [h.pole_id,show R t = R (-t) by simp [R],h.pole_id,h.even _ (abs_le.mpr (Ioo_subset_Icc_self ht))]
  exact fun _ ht => he (abs_le.mp ht)

end Test
end Vacuum.Fixed.Zonal.Change
