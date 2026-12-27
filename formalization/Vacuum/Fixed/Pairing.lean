module

public import Vacuum.Fixed.Legendre
public import Vacuum.Fixed.Meridian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Round pairing in height coordinates

The round sphere measure in t = −cos θ is 2π dt after integrating
over the azimuth. The fields only require continuity on the closed
height interval. Derivatives below are taken on its open interior.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Vacuum.Fixed.Zonal

abbrev heights := Icc (-1:ℝ) 1
abbrev strip := Ioo (-1:ℝ) 1
theorem ordered : (-1:ℝ) ≤ 1 := by norm_num

def pair (f g : ℝ → ℝ) : ℝ := 2*π * ∫ t in (-1:ℝ)..1, f t * g t

theorem area_pos : 0 < 2*π := mul_pos (by norm_num) pi_pos

variable {f g h : ℝ → ℝ}

theorem int_of_cont (hf : ContinuousOn f heights) : IntervalIntegrable f volume (-1) 1 :=
  hf.intervalIntegrable_of_Icc ordered

theorem pair_congr {u v : ℝ → ℝ} (hf : EqOn f u heights) (hg : EqOn g v heights) :
    pair f g = pair u v := by
  unfold pair
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ordered]
  intro x hx
  dsimp only
  rw [hf hx,hg hx]

theorem swap (f g : ℝ → ℝ) : pair f g = pair g f := by
  unfold pair
  simp_rw [mul_comm (f _) (g _)]

theorem pair_scale (a : ℝ) (f g : ℝ → ℝ) :
    pair (fun t => a*f t) g = a*pair f g := by
  unfold pair
  simp_rw [mul_assoc a (f _) (g _)]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem pair_scale_right (a : ℝ) (f g : ℝ → ℝ) :
    pair f (fun t => a*g t) = a*pair f g := by
  rw [swap,pair_scale,swap g f]

theorem pair_add (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hh : ContinuousOn h heights) : pair (fun t => f t+g t) h = pair f h + pair g h := by
  unfold pair
  simp_rw [add_mul (f _) (g _)]
  rw [intervalIntegral.integral_add (f := fun t => f t*h t) (g := fun t => g t*h t)
      (int_of_cont (hf.mul hh)) (int_of_cont (hg.mul hh)),
      mul_add]

theorem pair_sub (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hh : ContinuousOn h heights) : pair (fun t => f t-g t) h = pair f h - pair g h := by
  unfold pair
  simp_rw [sub_mul (f _) (g _)]
  rw [intervalIntegral.integral_sub (f := fun t => f t*h t) (g := fun t => g t*h t)
      (int_of_cont (hf.mul hh)) (int_of_cont (hg.mul hh)),
      mul_sub]

theorem pair_nonneg (f : ℝ → ℝ) : 0 ≤ pair f f := by
  unfold pair
  exact mul_nonneg area_pos.le
    (intervalIntegral.integral_nonneg ordered (fun _ _ => mul_self_nonneg _))

theorem pair_pos (hf : ContinuousOn f heights) {x : ℝ} (hx : x ∈ heights)
    (hn : f x ≠ 0) : 0 < pair f f := by
  unfold pair
  apply mul_pos area_pos
  exact intervalIntegral.integral_pos (by norm_num) (hf.mul hf)
    (fun _ _ => mul_self_nonneg _) ⟨x,hx,mul_self_pos.mpr hn⟩

theorem pair_eq_zero (hf : ContinuousOn f heights) (hz : pair f f = 0) :
    ∀ x ∈ heights, f x = 0 := by
  intro x hx
  by_contra hn
  exact (pair_pos hf hx hn).ne' hz

theorem pair_small (hf : ContinuousOn f heights) {e : ℝ} (he : ∀ x ∈ heights, |f x| ≤ e) :
    pair f f ≤ 4*π*e^2 := by
  have h : (∫ t in (-1:ℝ)..1, f t*f t) ≤ ∫ _ in (-1:ℝ)..1, e^2 := by
    refine intervalIntegral.integral_mono_on ordered (int_of_cont (hf.mul hf))
      (int_of_cont continuousOn_const) ?_
    intro x hx
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he x hx) _
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h area_pos.le).trans_eq (by ring)

theorem pair_reflect : pair (fun t => f (-t)) (fun t => g (-t)) = pair f g := by
  unfold pair
  rw [intervalIntegral.integral_comp_neg (fun t => f t*g t),neg_neg]

end Vacuum.Fixed.Zonal
