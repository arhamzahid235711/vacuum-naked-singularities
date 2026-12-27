module

public import Vacuum.Fixed.HodgeInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous variation of the field and the height

The lower-order chart still has enough derivatives to evaluate
the second curl continuously. Lowering the weights leaves every
evaluated height derivative unchanged.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.Zonal

variable {m j : ℕ}

theorem series_sub (hm : 2*j+3 ≤ m) (v w : Coeff) {t : ℝ} (ht : t ∈ heights) :
    series m j (v-w) t = series m j v t - series m j w t := by
  unfold series
  rw [← (term_sum hm v ht).tsum_sub (term_sum hm w ht)]
  apply tsum_congr
  intro i
  rw [term,term,term,map_sub]
  exact sub_mul _ _ _

theorem series_lower (m j : ℕ) (v : Coeff) :
    series (m+1) j v = series m j (lower 0 v) := by
  funext t
  apply tsum_congr
  intro i
  rw [term,term,unweight_apply,unweight_apply,lower_apply,Nat.add_zero,pow_succ,mul_inv_rev]
  rw [mul_comm (freq i)⁻¹, mul_assoc ((freq i)^m)⁻¹]
  rfl

theorem potential_sub (v w : Coeff) : potential (v-w) = potential v - potential w := by
  apply lp.ext
  funext i
  cases i with
  | zero => exact (sub_self 0).symm
  | succ i =>
    rw [potential,potential,potential,map_sub]; rfl

theorem potential_cont : Continuous potential := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun w : Coeff => 7/6 * ‖w-v‖) (𝓝 v) (𝓝 0) := by
    have ht : Tendsto (fun w : Coeff => w) (𝓝 v) (𝓝 v) := tendsto_id
    simpa using (ht.sub_const v).norm.const_mul (7/6)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun w => by
    rw [← potential_sub]; exact potential_bound _) h

theorem potential_lower (v : Coeff) : potential (lower 1 v) = lower 0 (potential v) := by
  apply lp.ext
  funext i
  cases i with
  | zero => simp [potential]
  | succ i =>
    rw [potential,potential,lower_apply,addMeanZero_succ,addMeanZero_succ,
      diagonal_apply,diagonal_apply,lower_apply,Nat.add_zero]
    ring1

theorem synth_lower (k : ℕ) (v : Coeff) :
    synthTwist (k+1) v = synthTwist k (lower 1 v) := by
  have he (j : ℕ) : series (k+1+4) j (potential v) = series (k+4) j (potential (lower 1 v)) :=
    by rw [potential_lower,show k+1+4 = k+4+1 by omega,series_lower]
  dsimp only [synthTwist]
  rw [he,he,he,he]

variable {X : Type*} [TopologicalSpace X] {S : Set X} {v : X → Coeff} {t : X → ℝ}

theorem series_joint (hm : 2*j+3 ≤ m) (hv : ContinuousOn v S)
    (ht : ContinuousOn t S) (hi : MapsTo t S heights) :
    ContinuousOn (fun x => series m j (v x) (t x)) S := by
  intro x hx
  have h₁ := ((series_cont hm (v x)).comp ht hi x hx).tendsto
  apply tendsto_of_tendsto_of_dist h₁
  have h₂ : Tendsto (fun y => chartBound j * ‖v x - v y‖) (𝓝[S] x) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (((hv x hx).tendsto.const_sub (v x)).norm.const_mul (chartBound j))
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h₂
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  rw [Function.comp_apply,Real.dist_eq,← series_sub hm _ _ (hi hy)]
  exact series_bound hm _ _ (hi hy)

end Vacuum.Fixed.Zonal
