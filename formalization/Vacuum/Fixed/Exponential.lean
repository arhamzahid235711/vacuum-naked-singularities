module

public import Vacuum.Fixed.Algebra
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentiating a metric profile

The independent term cancels in the perturbation, so positive powers
suffice. The majorant is derived from the algebra bound and summed in
the scalar norm, with no differentiability assumptions on higher jets.
-/

@[expose] public section
noncomputable section
open Set Filter Real
namespace Vacuum.Fixed.Zonal.Estimate
variable {k : ℕ} {f : ℝ → ℝ} {a : ℝ}

theorem of_sum {ι : Type*} {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (hk : 3 ≤ k) (h : ∀ i, Estimate k (F i) (A i))
    (ha : HasSum A a) (hf : ∀ t ∈ heights, HasSum (fun i => F i t) (f t)) :
    Estimate k f a := by
  have hm (i) (t) (ht : t ∈ heights) : ‖F i t‖ ≤ chartBound 0 * A i := by
    rw [Real.norm_eq_abs]
    exact (h i).uniform hk t ht
  have hs := ha.summable.mul_left (chartBound 0)
  have he : EqOn (fun x => ∑' i, F i x) f heights := fun _ hx => (hf _ hx).tsum_eq
  have hlim := (tendstoUniformlyOn_tsum hs hm).congr_right he
  have hc := (continuousOn_tsum (fun i => (h i).cont) hs hm).congr he.symm
  have hi : Invariant f := by
    intro t ht
    rw [← he (show -t ∈ heights from abs_le.mp (by rwa [abs_neg])),← he (abs_le.mp ht)]
    exact tsum_congr fun i => (h i).invariant t ht
  have hb : 0 ≤ a := by rw [← ha.tsum_eq]; exact tsum_nonneg fun i => (h i).nonneg
  refine of_limit hc hi hb (Eventually.of_forall fun s => (sum s h).cont) hlim ?_
  apply Eventually.of_forall
  intro s L
  exact ((sum s h).mono ((ha.summable.sum_le_tsum s
    (fun i _ => (h i).nonneg)).trans_eq ha.tsum_eq)).partial_bound L

theorem pow_succ (h : Estimate k f a) (hk : 4 ≤ k) (n : ℕ) :
    Estimate k (fun t => f t^(n+1)) (a * (productBound k 1*a)^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have he : productBound k 1 * (a * (productBound k 1*a)^n * a) =
        a * (productBound k 1*a)^(n+1) := by rw [_root_.pow_succ]; ring
    rw [← he]
    simpa only [_root_.pow_succ _ (n+1)] using ih.mul h hk

theorem taylor (h : Estimate k f a) (hk : 4 ≤ k) (n : ℕ) :
    Estimate k (fun t => f t^(n+1) / (n+1).factorial)
      (a * ((productBound k 1*a)^n / n.factorial)) := by
  have hp : 0 < (n.factorial:ℝ) := by positivity
  have hn : 0 < ((n+1).factorial:ℝ) := by positivity
  have hb := h.nonneg
  have hc := productBound_nonneg k zero_le_one
  have he := (h.pow_succ hk n).scale (((n+1).factorial:ℝ)⁻¹)
  simp_rw [← inv_mul_eq_div]
  apply he.mono
  rw [abs_of_pos (inv_pos.mpr hn),mul_left_comm a]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hp
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))) (by positivity)

theorem exp_sub_one (h : Estimate k f a) (hk : 4 ≤ k) :
    Estimate k (fun t => exp (f t)-1) (a * exp (productBound k 1*a)) := by
  rw [Real.exp_eq_exp_ℝ]
  refine of_sum (k := k) (by omega) (h.taylor hk)
    ((NormedSpace.expSeries_div_hasSum_exp (productBound k 1*a)).mul_left a) ?_
  intro t _
  simpa using (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp (f t))

end Vacuum.Fixed.Zonal.Estimate
