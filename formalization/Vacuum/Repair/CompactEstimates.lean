module

public import Vacuum.Repair.Positive

/-!
# Compactly supported inputs at fixed filling radius

One spare derivative controls the global Hölder quotients, with an
explicit conversion to the local weighted norm.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {α a b K R : ℝ} {f : Scalar}

lemma compact_radius (hc : HasCompactSupport f) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨R,hR,h⟩ := hc.isCompact.isBounded.subset_ball_lt 1 0
  refine ⟨R,hR.le,fun x hx => ?_⟩
  by_contra hh
  have hi : x ∈ tsupport f := subset_closure (s := Function.support f) hh
  exact hx.not_ge (by simpa using (mem_ball.mp (h hi)).le)

def jetPeak (f : Scalar) (m : ℕ) := wordMax m fun w => peak (jet w f)

lemma jetPeak_pos (f : Scalar) (m : ℕ) : 0 < jetPeak f m := wordMax_pos _ _

lemma jetPeak_bound (hf : ContDiff ℝ m f) (hc : HasCompactSupport f)
    (w : Word) (hw : w.length ≤ m) (x : Space) : |jet w f x| ≤ jetPeak f m :=
  (peak_bound (jet_continuous hf w hw) (jet_compact hc w) x).trans
    (wordMax_ge (fun u => peak (jet u f)) w hw)

lemma jet_lipschitz (hf : ContDiff ℝ (m+1:ℕ) f) (hc : HasCompactSupport f)
    (w : Word) (hw : w.length ≤ m) (x y : Space) :
    |jet w f x - jet w f y| ≤ 3 * jetPeak f (m+1) * ‖x-y‖ := by
  have h := finite_difference (norm_nonneg (x-y)) le_rfl
    (jet_differentiable hf w (by omega)) (fun _ => jetPeak f (m+1))
    (fun i z _ => jetPeak_bound hf hc (i::w) (by simpa) z)
  simpa [Index] using h

lemma interpolate {u t ε C : ℝ} (hα : 0 < α) (hα' : α < 1) (hu : 0 ≤ t)
    (he : 0 ≤ ε) (hc : 0 ≤ C) (h₀ : u ≤ C*ε) (h₁ : u ≤ C*t) :
    u ≤ C * ε^(1-α) * t^α := by
  have hb := sub_pos.mpr hα'
  by_cases h : t ≤ ε
  · apply h₁.trans
    have ht : t^(1-α) * t^α = t := by
      rw [← Real.rpow_add_of_nonneg hu hb.le hα.le, sub_add_cancel, Real.rpow_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq ht.symm) <|
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu h hb.le) (by positivity : 0 ≤ t^α)) hc
  apply h₀.trans
  have ht : ε^(1-α) * ε^α = ε := by
    rw [← Real.rpow_add_of_nonneg he hb.le hα.le, sub_add_cancel, Real.rpow_one]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ = _ := ht.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he (le_of_not_ge h) hα.le)
      (by positivity)

lemma jet_holder (hα : 0 < α) (hα' : α < 1) (hf : ContDiff ℝ (m+1:ℕ) f)
    (hc : HasCompactSupport f) (w : Word) (hw : w.length ≤ m) (x y : Space) :
    |jet w f x - jet w f y| ≤ 3 * jetPeak f (m+1) * ‖x-y‖^α := by
  have hp := jetPeak_pos f (m+1)
  have hh : |jet w f x - jet w f y| ≤ 3 * jetPeak f (m+1) * 1 := by
    apply (abs_sub _ _).trans
    linarith [jetPeak_bound hf hc w (by omega) x, jetPeak_bound hf hc w (by omega) y]
  simpa using interpolate hα hα' (norm_nonneg _) one_pos.le (by positivity) hh
    (jet_lipschitz hf hc w hw x y)

def compactCost (m : ℕ) (b R : ℝ) := (2*R) ^ (b + m + 1)

lemma compactCost_pos (m : ℕ) (b : ℝ) (hR : 0 < R) : 0 < compactCost m b R := by
  unfold compactCost
  positivity

lemma compactCost_bound {x : Space} {e : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    (hx : radius a x ≤ 2*R) (he : 0 ≤ e) (he' : e ≤ b+m+1) :
    1 ≤ compactCost m b R * radius a x ^ (-e) := by
  have hr := radius_pos ha x
  rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact (Real.rpow_le_rpow hr.le hx he).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 2*R) he')

end Vacuum.Repair
