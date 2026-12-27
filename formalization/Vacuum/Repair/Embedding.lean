module

public import Vacuum.Repair.EnergyNorm

/-!
# Cartesian supremum control from two square-integrable spatial derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

open Newton

def Vanishes (R : ℝ) (f : Scalar) := ∀ x, R < ‖x‖ → f x = 0

def kernelSize (R : ℝ) := Real.sqrt (∫ x in ball 0 (3*R), kernel x^2)

def embedding (R : ℝ) := 3 * kernelSize R

lemma kernelSize_nonneg (R : ℝ) : 0 ≤ kernelSize R := Real.sqrt_nonneg _

lemma embedding_nonneg (R : ℝ) : 0 ≤ embedding R :=
  mul_nonneg (by norm_num) (kernelSize_nonneg _)

variable {A B R : ℝ} {f g : Scalar} {x : Space}

lemma Vanishes.compact (h : Vanishes R f) : HasCompactSupport f := compact_of_exterior h

lemma Vanishes.jet (h : Vanishes R f) (w : Word) : Vanishes R (jet w f) :=
  fun _ hx => jet_outside h w hx

lemma Vanishes.add (h : Vanishes R f) (k : Vanishes R g) : Vanishes R (f+g) := by
  intro x hx
  simp [h x hx,k x hx]

lemma Vanishes.mul (h : Vanishes R f) (g : Scalar) : Vanishes R (f*g) := by
  intro x hx
  simp [h x hx]

lemma Vanishes.smul (h : Vanishes R f) (t : ℝ) : Vanishes R (t • f) := by
  intro x hx
  simp [h x hx]

theorem kernel_sq_integrable (hR : 0 < R) :
    IntegrableOn (fun x => kernel x^2) (ball 0 (3*R)) := by
  have he : (fun x => kernel x^2) = fun x : Space =>
      normalization^2 * ‖x‖^(-(2:ℝ)) := by
    funext x
    rw [kernel,mul_pow,neg_sq,inv_pow,Real.rpow_neg (norm_nonneg x),Real.rpow_two]
  rw [he]
  exact (integrable_singular_ball (by norm_num : (2:ℝ) < 3)
    (by positivity : 0 < 3*R)).const_mul _

lemma kernel_localized (hR : 0 < R) (h : Vanishes R f) (hx : ‖x‖ ≤ R) :
    (∫ z in ball 0 (3*R), kernel z * f (x-z)) = potential f x := by
  rw [potential,conv_apply]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [mem_ball,dist_zero_right,not_lt] at hz
  have hh : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by simpa using norm_sub_le x (x-z)
  rw [h _ (by linarith),mul_zero]

theorem potential_local_bound (hR : 0 < R) (h : Vanishes R f)
    (hf : L2Bound A f) (hx : ‖x‖ ≤ R) : |potential f x| ≤ kernelSize R * A := by
  let s := ball (0:Space) (3*R)
  have hF := kernel_sq_integrable hR
  have hG := hf.toTest.sq.comp_sub_left x
  have hFG := potential_integrable hf.smooth.continuous h.compact x
  have hh := cauchy_square (F := kernel) (G := fun z => f (x-z)) (μ := volume.restrict s)
    hF hG.integrableOn hFG.integrableOn
  rw [kernel_localized hR h hx] at hh
  have ht : (∫ z in s, f (x-z)^2) ≤ A^2 := by
    apply (setIntegral_le_integral hG (.of_forall fun _ => sq_nonneg _)).trans
    rw [integral_sub_left_eq_self (fun z => f z^2)]
    exact hf.bound
  have hp : 0 ≤ ∫ z in s, kernel z^2 := integral_nonneg (fun _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (kernelSize_nonneg _) hf.nonneg)
  rw [sq_abs,mul_pow,kernelSize,Real.sq_sqrt hp]
  exact hh.trans (mul_le_mul_of_nonneg_left ht hp)

theorem Test.representation (hf : Test f) (x : Space) :
    f x = ∑ i, potential (jet [i,i] f) x := by
  obtain ⟨K,hK⟩ := smooth_weighted (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2+2)
    hf.smooth hf.compact 0
  have he := (Newton.inverse one_pos (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num) (by norm_num) hK hf.compact).1
  apply (congrFun he x).symm.trans
  exact Finset.sum_congr rfl (fun i _ => congrFun (differentiated hf.smooth hf.compact [i,i]) x)

theorem compact_embedding (hR : 0 < R) (hs : Vanishes R f) (hf : ContDiff ℝ ∞ f)
    (h : ∀ i, L2Bound A (jet [i,i] f)) (x : Space) :
    |f x| ≤ embedding R * A := by
  by_cases hx : ‖x‖ ≤ R
  · rw [Test.representation ⟨hf,hs.compact⟩ x]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ =>
      potential_local_bound hR (hs.jet [i,i]) (h i) hx)).trans
    simp [embedding,Index,mul_assoc]
  rw [hs x (lt_of_not_ge hx),abs_zero]
  exact mul_nonneg (embedding_nonneg _) (h 0).nonneg

end Wave
end Vacuum.Repair
