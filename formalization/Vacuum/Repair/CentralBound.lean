module

public import Vacuum.Repair.Translation

/-!
# Uniform L² control and consistency of central differences
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def correlation (g f : Scalar) : Scalar := conv (fun z => g (-z)) f

variable {A B τ : ℝ} {f g : Scalar} {i : Index}

lemma correlation_pair (g f : Scalar) (u : Space) : correlation g f u = pair g (move u f) := by
  rw [correlation,conv_apply,← integral_neg_eq_self _ volume]
  simp only [neg_neg,sub_neg_eq_add,pair,move,add_comm u]

lemma correlation_diff (hg : Test g) (hf : Test f) (i : Index) :
    diff i (correlation g f) = correlation g (diff i f) :=
  diff_conv_right (hg.smooth.continuous.comp continuous_neg) hf.compact
    (hf.smooth.of_le (by simp)) i

lemma correlation_central (hg : Test g) (hf : Test f) (τ : ℝ) (i : Index) :
    central τ i (correlation g f) 0 = pair g (Wave.central τ i f) := by
  rw [central_apply,zero_add,zero_sub,correlation_pair,correlation_pair,central,pair_smul_right,
    hg.pair_sub_right (hf.move _) (hf.move _),div_eq_inv_mul]

theorem central_duality (hg : L2Bound B g) (hf : Test f) (hd : L2Bound A (diff i f))
    (hτ : 0 < τ) : |pair g (Wave.central τ i f)| ≤ B*A := by
  have hc : ContDiff ℝ ∞ (correlation g f) := by
    rw [correlation,conv_comm]
    exact conv_smooth hf.smooth hf.compact (hg.smooth.continuous.comp continuous_neg)
  obtain ⟨c,_,he⟩ := central_slope (hc.differentiable (by simp)) hτ i 0
  rw [← correlation_central hg.toTest hf,he,correlation_diff hg.toTest hf,correlation_pair]
  exact hg.cs (hd.move _)

theorem Test.central_bound (hf : Test f) (hd : L2Bound A (diff i f)) (hτ : 0 < τ) :
    L2Bound A (Wave.central τ i f) := by
  let g := Wave.central τ i f
  have hg : Test g := hf.central _ _
  have hs := central_duality hg.bounded hf hd hτ
  have he : pair g (Wave.central τ i f) = square g := by simp only [pair,square,_root_.sq,g]
  rw [he,abs_of_nonneg (square_nonneg _)] at hs
  have hA := hd.nonneg
  have hb := Real.sqrt_nonneg (square g)
  have hh := Real.sq_sqrt (square_nonneg g)
  have hl : Real.sqrt (square g) ≤ A := by nlinarith
  exact ⟨hg,hA,hh.ge.trans (pow_le_pow_left₀ hb hl 2)⟩

lemma central_sup (hf : Differentiable ℝ f) (h : ∀ x, |diff i f x| ≤ A) (hτ : 0 < τ)
    (x : Space) : |Wave.central τ i f x| ≤ A := by
  obtain ⟨c,_,he⟩ := central_slope hf hτ i x
  rw [he]
  exact h _

lemma central_error (hf : Differentiable ℝ f)
    (h : ∀ x y, |diff i f x - diff i f y| ≤ A * ‖x-y‖) (hA : 0 ≤ A)
    (hτ : 0 < τ) (x : Space) : |Wave.central τ i f x - diff i f x| ≤ A * τ := by
  obtain ⟨c,hc,he⟩ := central_slope hf hτ i x
  rw [he]
  apply (h _ _).trans
  rw [add_sub_cancel_left,norm_smul,axis_norm,mul_one,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hc.1.le,hc.2.le⟩) hA

end Wave
end Vacuum.Repair
