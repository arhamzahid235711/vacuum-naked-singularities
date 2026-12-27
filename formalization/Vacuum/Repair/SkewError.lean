module

public import Vacuum.Repair.CentralBound

/-!
# Energy cancellation for a variable symmetric principal coefficient
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {A B C τ : ℝ} {f g a : Scalar} {i : Index}

lemma move_estimate (ha : Differentiable ℝ a) (hd : ∀ x, |diff i a x| ≤ A)
    (hτ : 0 < τ) (x : Space) :
    |(move (τ • axis i) a - a) x| ≤ A*τ := by
  obtain ⟨u,_,hu⟩ := slope_axis ha hτ i x
  rw [Pi.sub_apply,move,← (eq_div_iff hτ.ne').mp hu,abs_mul,abs_of_pos hτ]
  exact mul_le_mul_of_nonneg_right (hd _) hτ.le

lemma move_estimate_neg (ha : Differentiable ℝ a) (hd : ∀ x, |diff i a x| ≤ A)
    (hτ : 0 < τ) (x : Space) :
    |(move (-(τ • axis i)) a - a) x| ≤ A*τ := by
  have h := move_estimate ha hd hτ (x + -(τ • axis i))
  rw [Pi.sub_apply,move,neg_add_cancel_right, abs_sub_comm] at h
  exact h

def comm (τ : ℝ) (i : Index) (a f : Scalar) := central τ i (a*f) - a * central τ i f

lemma comm_identity (τ : ℝ) (i : Index) (a f : Scalar) :
    comm τ i a f = (τ+τ)⁻¹ • ((move (τ • axis i) a - a) * move (τ • axis i) f -
      (move (-(τ • axis i)) a - a) * move (-(τ • axis i)) f) := by
  funext x
  simp only [comm,central,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,move]
  ring

theorem comm_bound (ha : ContDiff ℝ ∞ a) (hd : ∀ x, |diff i a x| ≤ A)
    (hτ : 0 < τ) (hf : L2Bound B f) : L2Bound (A*B) (comm τ i a f) := by
  have hh := (((hf.move (τ • axis i)).mul_left (g := move (τ • axis i) a-a)
    ((move_smooth ha _).sub ha) (move_estimate (ha.differentiable (by simp)) hd hτ)).sub
    ((hf.move (-(τ • axis i))).mul_left (g := move (-(τ • axis i)) a-a)
    ((move_smooth ha _).sub ha) (move_estimate_neg (ha.differentiable (by simp)) hd hτ))).smul
      (τ+τ)⁻¹
  rw [abs_of_pos (by positivity : 0 < (τ+τ)⁻¹),
    show (τ+τ)⁻¹*(A*τ*B+A*τ*B) = A*B by field_simp] at hh
  rw [comm_identity]
  exact hh

lemma pair_factor (f a g : Scalar) : pair f (a*g) = pair (a*f) g := by
  simp only [pair,Pi.mul_apply,mul_assoc,mul_left_comm (f _) (a _)]

theorem pair_identity (ha : ContDiff ℝ ∞ a) (hf : Test f) (hg : Test g) (τ : ℝ) (i : Index) :
    pair f (a*central τ i g) + pair g (a*central τ i f) = -pair g (comm τ i a f) := by
  have haf : Test (a*f) := by rw [mul_comm]; exact hf.mul ha
  have hac : Test (a*central τ i f) := by rw [mul_comm]; exact (hf.central τ i).mul ha
  rw [comm, hg.pair_sub_right (haf.central τ i) hac,pair_factor,central_skew haf hg]
  ring

theorem pair_estimate (ha : ContDiff ℝ ∞ a) (hd : ∀ x, |diff i a x| ≤ A) (hτ : 0 < τ)
    (hf : L2Bound B f) (hg : L2Bound C g) :
    |pair f (a*central τ i g) + pair g (a*central τ i f)| ≤ C*(A*B) := by
  rw [pair_identity ha hf.toTest hg.toTest, abs_neg]
  exact hg.cs (comm_bound ha hd hτ hf)

end Wave
end Vacuum.Repair
