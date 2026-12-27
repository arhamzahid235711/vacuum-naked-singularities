module

public import Vacuum.Fixed.Error
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching weighted coefficient arrays to angular fields

The expansion and displacement coordinates use m = k+1 and m = 2,
respectively. The distinction matters in the proof of (11).
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal

def Represents (m : ℕ) (c : Coeff) (f : ℝ → ℝ) : Prop :=
  ∀ i, unweight m c i = moment f (2*i)

variable {m k : ℕ} {u c c' : Coeff} {f g d p w : ℝ → ℝ}

theorem Represents.coordinate (h : Represents m c f) (i : ℕ) :
    c i = freq i ^ m * moment f (2*i) := by
  rw [← h,unweight_apply,mul_inv_cancel_left₀ (pow_pos (freq_pos i) _).ne']

theorem Represents.unique (h : Represents m c f) (h' : Represents m c' f) : c = c' := by
  apply lp.ext
  funext i
  rw [h.coordinate,h'.coordinate]

theorem Represents.zero (h : Represents m c f) (hf : ContinuousOn f heights)
    (hi : ∀ x, |x| ≤ 1 → f (-x) = f x) (hz : c = 0) :
    ∀ x ∈ heights, f x = 0 := by
  apply even_unique hf hi
  intro n
  rw [← h n,hz,map_zero]
  rfl

theorem level_even (i : ℕ) : level (2*i) = eigen i := by
  simp [level,eigen]

theorem Represents.h2 (hu : Represents 2 u d) (hd : Laplace d p w)
    (hi : ∀ x, |x| ≤ 1 → d (-x) = d x) :
    ‖u‖^2 = pair (fun t => d t-w t) (fun t => d t-w t) := by
  apply even_norm (show ContinuousOn (fun t => d t-w t) heights from hd.val.sub hd.lap)
  · intro n
    rw [moment_sub hd.val hd.lap,hd.moment_eq,moment_odd hi]
    ring
  intro i
  rw [hu.coordinate,freq_sq,moment_sub hd.val hd.lap,hd.moment_eq,level_even]
  ring

def err (f g d w : ℝ → ℝ) (t : ℝ) := g t - f t + 2*(w t + 2*d t)

theorem Laplace.error (hd : Laplace d p w) (hf : ContinuousOn f heights)
    (hg : ContinuousOn g heights) : ContinuousOn (err f g d w) heights :=
  (hg.sub hf).add (continuousOn_const.mul (hd.lap.add (continuousOn_const.mul hd.val)))

theorem error_coordinate (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hd : Laplace d p w) (hu : Represents 2 u d) (hc : Represents (k+1) c f)
    (hc' : Represents (k+1) c' g) (i : ℕ) :
    (unweight (k+1) (c' - c) + cutLinear u) i = moment (err f g d w) (2*i) := by
  have h₁ : ContinuousOn (fun t => g t - f t) heights := hg.sub hf
  have h₂ : ContinuousOn (fun t => 2 * d t) heights := continuousOn_const.mul hd.val
  have h₃ : ContinuousOn (fun t => 2 * (w t + 2*d t)) heights :=
    continuousOn_const.mul (hd.lap.add h₂)
  rw [map_sub]
  change unweight _ c' i - unweight _ c i + cutLinear u i = _
  unfold err
  rw [hc' i,hc i,cutLinear_apply,hu i,moment_add h₁ h₃,moment_sub hg hf,moment_scale,
    moment_add hd.lap h₂,moment_scale,hd.moment_eq,level_even]
  ring

theorem remainder (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hd : Laplace d p w) (hi : ∀ x, |x| ≤ 1 → d (-x) = d x)
    (hu : Represents 2 u d) (hc : Represents (k+1) c f)
    (hc' : Represents (k+1) c' g) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ t ∈ strip, err f g d w t ^ 2 ≤ a^2 * density d p w t) :
    CutRemainder k c c' u a := by
  have hE := hd.error hf hg
  have hr := (norm_bound hE (error_coordinate hf hg hd hu hc hc')).trans
    (hd.integral_bound hE he)
  rw [← hu.h2 hd hi,← mul_pow] at hr
  exact le_of_sq_le_sq hr (by positivity)

end Vacuum.Fixed.Zonal
