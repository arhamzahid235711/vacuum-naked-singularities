module

public import Vacuum.Geometry.StripEnvelope
import Mathlib.Tactic.Ring

/-!
Pointwise domination by the low envelope. A weight depending only
on the signed ratio stays outside each derivative in the proof.
The estimate is uniform up to either end of the doubled interval.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Set Filter Calc

variable {a b s v σ A : ℝ} {n k : ℕ} {x : Vec} {f : Scalar}

theorem ratioDensity_nonneg (F : Vec → ℝ) (hn : ∀ y, 0 ≤ F y) (s : ℝ) (hv : v ∈ doubled) :
    slice (s*v) v F ≤ ratioDensity F s v :=
  le_mul_of_one_le_left (integral_nonneg fun _ => hn _) hv.1

theorem ratio_bound (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ n f y)
    (hk : k+3 ≤ n) (hx : x ∈ RatioBand.strip a b) :
    sumSq k f x ≤ slabCost k * ratioMass (sumSq n f) (x 0/x 1) := by
  obtain ⟨hv,hs,h₂,h₃⟩ := RatioBand.strip_iff.mp hx
  have hh := ratioDensity_cont (F:=sumSq n f)
    (fun y hy => (sumSq_cont (hf _ hy)).continuousWithinAt)
  have hc : ContinuousOn (ratioDensity (sumSq n f) (x 0/x 1)) doubled :=
    hh.comp (f:=fun t => (x 0/x 1,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨hs,h⟩)
  have ha := ratio_sobolev (s:=x 0/x 1) (f:=f)
    (fun _ ht _ hz => hf _ (travel_mem hs ht hz)) hk hv (square_point h₂ h₃)
      (hc.integrableOn_compact isCompact_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
        ratioDensity_nonneg _ (fun _ => sumSq_nonneg ..) _ ht)
  change sumSq k f (travel (x 0/x 1) (angles x) (x 1)) ≤ _ at ha
  rw [travel_self hv] at ha
  exact ha

theorem ratioMass_weight (σ : ℝ) (n : ℕ) (f : Scalar) (s : ℝ) :
    ratioMass (weightedSum n σ f) s = |s|^σ * ratioMass (sumSq n f) s := by
  unfold ratioMass
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hp := zero_lt_one.trans_le ht.1
  unfold ratioDensity slice
  dsimp only
  rw [mul_left_comm (|s|^σ)]
  apply congrArg (t * ·)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun disk_measurable
  intro z _
  have he : mag σ (place (s*t) t z) = |s| ^ σ := by
    change |s*t/t| ^ σ = _
    rw [mul_div_cancel_right₀ _ hp.ne']
  exact congrArg (· * _) he

theorem weighted_cont (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ n f y)
    (hs : 0 ≤ σ) : ContinuousOn (weightedSum n σ f) (RatioBand.strip a b) := by
  intro y hy
  have hp := zero_lt_one.trans_le (RatioBand.strip_iff.mp hy).1.1
  have hh : ContinuousAt (mag σ) y :=
    (((continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt
      hp.ne').abs).rpow_const (Or.inr hs)
  exact (hh.mul (sumSq_cont (hf _ hy))).continuousWithinAt

theorem weighted_envelope (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ n f y)
    (hs : 0 ≤ σ) (hab : a ≤ b) (hk : k+3 ≤ n)
    (hi : (∫ y in RatioBand.strip a b, weightedSum n σ f y) ≤ A) :
    ∃ P, MixedLow P (2*(slabCost k*A)) ∧ ∀ x ∈ RatioBand.strip a b,
      weightedSum k σ f x ≤ P (x 1) (x 0) := by
  refine ⟨_,ratio_envelope (weighted_cont hf hs)
    (fun _ _ => mul_nonneg (mag_nonneg ..) (sumSq_nonneg ..)) hab k hi,?_⟩
  intro y hy
  obtain ⟨hv,hr,_⟩ := RatioBand.strip_iff.mp hy
  rw [ratioEnvelope_eq _ _ hv hr,ratioMass_weight,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ratio_bound hf hk hy) (mag_nonneg ..)

end Vacuum.Geometry.Spin.Spherical.Round
