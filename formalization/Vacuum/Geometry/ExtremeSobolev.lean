module

public import Vacuum.Geometry.RadialSobolev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform pointwise estimate for the signed ratio weight. For the
extreme curvature the exponent on the square is 7/3. The constant
does not depend on the number of dyadic scales or any smooth
regularization near zero.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Set Filter Calc

def fullCost (k : ℕ) (σ : ℝ) := 2 * oneCost k * 2^σ * slabCost (k+1)

theorem fullCost_nonneg (k : ℕ) (σ : ℝ) : 0 ≤ fullCost k σ := by
  have ho := oneCost_nonneg k
  have hs := slabCost_nonneg (k+1)
  unfold fullCost
  positivity

variable {a b s v σ A : ℝ} {z : Point} {n k : ℕ} {f : Scalar}

theorem dyadic_integral (ha : a ≤ 0) (hb : 0 ≤ b) (hs : s ∈ Icc a b)
    (hv : v ∈ doubled) (hz : z ∈ disk)
    (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ n f y) (hσ : 0 ≤ σ) (hk : k+4 ≤ n) :
    |s|^σ * (∫ t in doubled, sumSq (k+1) f (dyadicPath s v z t)) ≤
      (2^σ * slabCost (k+1)) *
        ∫ t in doubled, ratioMass (weightedSum n σ f) (s/2*t) := by
  have hm (t : ℝ) (ht : t ∈ doubled) := travel_mem (dyadic_segment ha hb hs ht) hv hz
  have hi : IntegrableOn (fun t => sumSq (k+1) f (dyadicPath s v z t)) doubled :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun t ht =>
      ((sumSq_cont ((hf _ (hm t ht)).of_le (Nat.cast_le.mpr (show k+1 ≤ n by omega)))).comp
        (f:=dyadicPath s v z) (dyadic_derivative s v z t).continuousAt).continuousWithinAt
  have hp := (ratioMass_cont (weighted_cont hf hσ)).comp
    (f:=fun t => s/2*t) (by fun_prop) (fun _ ht => dyadic_segment ha hb hs ht)
  rw [← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on (hi.const_mul _) ((hp.integrableOn_compact isCompact_Icc).const_mul _)
    measurableSet_Icc
  intro t ht
  dsimp only [Function.comp_def]
  have hh := ratio_bound hf (k:=k+1) (by omega) (hm t ht)
  change sumSq _ _ (travel _ _ _) ≤ _ * ratioMass _ (s/2*t*v/v) at hh
  rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv.1).ne'] at hh
  rw [ratioMass_weight]
  apply (mul_le_mul (dyadic_weight hσ s ht) hh (sumSq_nonneg ..) (by positivity)).trans_eq
  ring

theorem dyadic_estimate (ha : a ≤ 0) (hb : 0 ≤ b) (hs : s ∈ Icc a b) (h₀ : s ≠ 0)
    (hv : v ∈ doubled) (hz : z ∈ disk) (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ n f y)
    (hσ : 0 ≤ σ) (hk : k+4 ≤ n) (hi : (∫ y in RatioBand.strip a b, weightedSum n σ f y) ≤ A) :
    |s|^(σ+1) * sumSq k f (travel s z v) ≤ fullCost k σ * A := by
  have h₁ := dyadic_average (k:=k) (f:=f) ha hb hs hv hz fun y hy =>
    (hf y hy).of_le (Nat.cast_le.mpr (by omega))
  have h₂ := dyadic_integral ha hb hs hv hz hf hσ hk
  have hc := weighted_cont hf hσ
  have h₃ := dyadic_mass (ratioMass_cont hc) (fun _ ht =>
    ratioMass_nonneg (fun _ _ => mul_nonneg (mag_nonneg ..) (sumSq_nonneg ..)) ht) ha hb hs h₀
  rw [ratioMass_eq (ha.trans hb) (hc.integrableOn_compact (RatioBand.compact a b))] at h₃
  have hh := h₃.trans (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
  have ho := oneCost_nonneg k
  have hp := slabCost_nonneg (k+1)
  rw [Real.rpow_add (abs_pos.mpr h₀),Real.rpow_one]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
  have hq := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ |s| * oneCost k)
  exact (le_of_eq (by ring)).trans (hq.trans ((le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ oneCost k * (2^σ * slabCost (k+1)))).trans_eq
      (by unfold fullCost; ring))))

end Vacuum.Geometry.Spin.Spherical.Round
