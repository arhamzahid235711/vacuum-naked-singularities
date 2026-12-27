module

public import Vacuum.Repair.Spatial

/-!
# Real scalar energy and exact Cauchy estimates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {A B C t : ℝ} {f g h : Scalar}

theorem cauchy_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : Integrable (fun x => F x ^ 2) μ)
    (hG : Integrable (fun x => G x ^ 2) μ)
    (hFG : Integrable (fun x => F x * G x) μ) :
    (∫ x, F x * G x ∂μ)^2 ≤ (∫ x, F x^2 ∂μ) * (∫ x, G x^2 ∂μ) := by
  have hh (s : ℝ) : 0 ≤ (∫ x, F x^2 ∂μ) * (s*s) + (2*(∫ x, F x*G x ∂μ))*s +
      (∫ x, G x^2 ∂μ) := by
    rw [mul_assoc 2,← integral_mul_const,← integral_mul_const,← integral_const_mul,
      ← integral_add (hF.mul_const _) ((hFG.mul_const s).const_mul 2),
      ← integral_add ((hF.mul_const _).fun_add ((hFG.mul_const s).const_mul 2)) hG]
    exact integral_nonneg fun x => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (s*F x+G x)]
  have he := discrim_le_zero hh
  unfold discrim at he
  nlinarith

def square (f : Scalar) := ∫ x, f x ^ 2

def pair (f g : Scalar) := ∫ x, f x * g x

lemma square_nonneg (f : Scalar) : 0 ≤ square f := integral_nonneg (fun _ => sq_nonneg _)

@[simp] lemma square_zero : square 0 = 0 := by simp [square]

lemma square_smul (t : ℝ) (f : Scalar) : square (t • f) = t^2 * square f := by
  simp [square,mul_pow,integral_const_mul]

lemma pair_comm (f g : Scalar) : pair f g = pair g f := by
  simp only [pair,mul_comm]

lemma pair_smul_right (f g : Scalar) (t : ℝ) : pair f (t • g) = t * pair f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_left_comm _ t, integral_const_mul]

structure Test (f : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

namespace Test

lemma zero : Test 0 := ⟨contDiff_const,HasCompactSupport.zero⟩

lemma add (hf : Test f) (hg : Test g) : Test (f+g) :=
  ⟨hf.smooth.add hg.smooth,hf.compact.add hg.compact⟩

lemma sub (hf : Test f) (hg : Test g) : Test (f-g) :=
  ⟨hf.smooth.sub hg.smooth,hf.compact.sub hg.compact⟩

lemma smul (hf : Test f) (t : ℝ) : Test (t • f) :=
  ⟨contDiff_const.smul hf.smooth, hf.compact.comp_left (g := (t * ·)) (mul_zero _)⟩

lemma mul (hf : Test f) (hg : ContDiff ℝ ∞ g) : Test (f*g) :=
  ⟨hf.smooth.mul hg,hf.compact.mul_right⟩

lemma jets (hf : Test f) (w : Word) : Test (jet w f) :=
  ⟨jet_smooth hf.smooth w,jet_compact hf.compact w⟩

lemma integral (hf : Test f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma sq (hf : Test f) : Integrable (fun x => f x^2) := by
  simp only [_root_.sq]
  exact (hf.mul hf.smooth).integral

lemma integral_pair (hf : Test f) (hg : Test g) : Integrable (fun x => f x*g x) :=
  (hf.mul hg.smooth).integral

lemma cs (hf : Test f) (hg : Test g) : pair f g ^ 2 ≤ square f * square g :=
  cauchy_square hf.sq hg.sq (hf.integral_pair hg)

lemma pair_add_right (hf : Test f) (hg : Test g) (hh : Test h) :
    pair f (g+h) = pair f g + pair f h := by
  simp only [pair,Pi.add_apply,mul_add]
  exact integral_add (hf.integral_pair hg) (hf.integral_pair hh)

lemma pair_sub_right (hf : Test f) (hg : Test g) (hh : Test h) :
    pair f (g-h) = pair f g - pair f h := by
  simp only [pair,Pi.sub_apply,mul_sub]
  exact integral_sub (hf.integral_pair hg) (hf.integral_pair hh)

lemma square_add (hf : Test f) (hg : Test g) :
    square (f+g) = square f + 2 * pair f g + square g := by
  unfold square pair
  simp only [Pi.add_apply,add_sq, mul_assoc (2:ℝ)]
  rw [integral_add (hf.sq.fun_add ((hf.integral_pair hg).const_mul _)) hg.sq,
    integral_add hf.sq ((hf.integral_pair hg).const_mul _),integral_const_mul]

lemma euler (hf : Test f) (hg : Test g) (t : ℝ) :
    square (f+t • g) = square f + 2*t*pair f g + t^2*square g := by
  rw [hf.square_add (hg.smul t),pair_smul_right,square_smul,mul_assoc (2:ℝ)]

end Test

end Wave
end Vacuum.Repair
