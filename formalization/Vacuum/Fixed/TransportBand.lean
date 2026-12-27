module

public import Vacuum.Fixed.TransportTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform transport control on the finite auxiliary scalar band

The scalar band includes the constant. The norm is the maximum
norm of the weighted entries, with k fixed.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change

variable {n k : ℕ}

theorem polynomial_smooth (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun t => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial i a => simpa using contDiff_const.mul (contDiff_id.pow _)

theorem mode_test (i : ℕ) : Test (base i) := by
  refine ⟨contDiff_const.mul (polynomial_smooth _),?_⟩
  intro t _
  have he := congrFun (mode_reflect (2*i)) t
  rw [pow_mul] at he
  norm_num at he
  exact he

def unit (i : ℕ) : Coeff := lp.single 2 i 1

theorem unit_test (k i : ℕ) :
    ∃ f, Test f ∧ Represents k (unit i) f := by
  refine ⟨_,(mode_test i).scale ((freq i^k)⁻¹),?_⟩
  intro j
  rw [unweight_apply,unit,base,moment_scale,moment_mode]
  by_cases he : j = i
  · subst j
    rw [lp.single_apply_self,ite_eq_left rfl]
  rw [lp.single_apply_ne _ _ _ he,ite_eq_right (by omega : 2*i ≠ 2*j),mul_zero,mul_zero]

theorem extend_eq (l : Band n) : extend l = ∑ i : Fin n, l i • unit i.val := by
  unfold extend
  apply Finset.sum_congr rfl
  intro i _
  apply lp.ext
  funext j
  change (lp.single 2 i.val (l i) : Coeff) j = l i * (unit i.val) j
  unfold unit
  by_cases he : j = i.val
  · subst j
    rw [lp.single_apply_self,lp.single_apply_self,mul_one]
  rw [lp.single_apply_ne _ _ _ he,lp.single_apply_ne _ _ _ he,mul_zero]

theorem band_transport (n : ℕ) (hk : 15 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ a : Axis k, ∀ r e, InverseAt k a r e →
      ∀ l : Band n, ‖e (extend l)-extend l‖ ≤ C*a.d*‖l‖ := by
  have hu (i : Fin n) : ∃ C, 0 ≤ C ∧ ∀ a : Axis k, ∀ r e, InverseAt k a r e →
      ‖e (unit i.val)-unit i.val‖ ≤ C*a.d := by
    obtain ⟨f,hf,hx⟩ := unit_test k i
    exact hf.transport hk hx
  choose C hc hb using hu
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => hc _),?_⟩
  intro a r e he l
  rw [extend_eq,map_sum,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [map_smul,← smul_sub,norm_smul,mul_comm]
  exact mul_le_mul (hb i a r e he) (norm_le_pi_norm l i) (norm_nonneg _)
    (mul_nonneg (hc i) a.nonneg)

theorem band_test (k : ℕ) (l : Band n) : ∃ f, Test f ∧ Represents k (extend l) f := by
  choose f hf hv using fun i : Fin n => unit_test k i
  let g (i : Fin n) (t : ℝ) := l i*f i t
  have hg (i) : Test (g i) := (hf i).scale _
  refine ⟨_,Test.sum Finset.univ hg,?_⟩
  intro i
  rw [extend_eq,map_sum,FunLike.coe_sum,Finset.sum_apply,
    moment_finite (fun j => (hg j).smooth.continuous.continuousOn)]
  exact Finset.sum_congr rfl fun j _ => ((hv j).scale (l j)) i

end Vacuum.Fixed.Zonal.Change
