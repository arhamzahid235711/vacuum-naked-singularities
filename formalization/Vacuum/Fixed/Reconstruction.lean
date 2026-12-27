module

public import Vacuum.Fixed.Series
public import Vacuum.Fixed.LowEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact recovery of the Sobolev array

Finite partial sums recover each normalized mode once its degree
is included. Uniform convergence yields exact moments for the full
field. Uniqueness follows from the even Parseval identity.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.Zonal

theorem moment_finite {ι : Type*} {F : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (F i) heights) (s : Finset ι) (n : ℕ) :
    moment (fun t => ∑ i ∈ s, F i t) n = ∑ i ∈ s, moment (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [moment_zero]
  | @insert a s ha ih =>
    have hc : ContinuousOn (fun t => ∑ i ∈ s, F i t) heights :=
      continuousOn_finsetSum s (fun i _ => hf i)
    simp_rw [Finset.sum_insert ha]
    rw [moment_add (hf a) hc,ih]

theorem moment_partial (m : ℕ) (v : Coeff) (s : Finset ℕ) (n : ℕ) (hn : n ∈ s) :
    moment (fun t => ∑ i ∈ s, term m 0 v i t) (2*n) = unweight m v n := by
  rw [moment_finite (term_cont _ _ _),Finset.sum_eq_single_of_mem n hn]
  · unfold term
    rw [dmode_zero,moment_scale,moment_mode]
    simp
  intro i _ hi
  unfold term
  rw [dmode_zero,moment_scale,moment_mode,ite_eq_right (by omega : 2*i ≠ 2*n),mul_zero]

variable {m j : ℕ} {v : Coeff} {f g : ℝ → ℝ}

theorem series_represents (hm : 3 ≤ m) (v : Coeff) : Represents m v (series m 0 v) := by
  intro n
  have hc (s : Finset ℕ) : ContinuousOn (fun t => ∑ i ∈ s, term m 0 v i t) heights :=
    continuousOn_finsetSum s (fun i _ => term_cont _ _ _ _)
  have h := moment_limit (series_cont hm v) (Eventually.of_forall hc) (series_limit hm v) (2*n)
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hs
  exact (moment_partial m v s n (hs (by simp))).symm

theorem series_invariant (m : ℕ) (v : Coeff) : Invariant (series m 0 v) := by
  intro t _
  apply tsum_congr
  intro i
  have he := congrFun (mode_reflect (2*i)) t
  rw [term,term,dmode_zero,he,pow_mul]
  norm_num

theorem Represents.same {u : Coeff} (h : Represents m u f) (k : Represents m u g)
    (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hi : Invariant f) (hj : Invariant g) : EqOn f g heights := by
  have hd : ContinuousOn (fun t => f t - g t) heights := hf.sub hg
  have he : Invariant (fun t => f t - g t) := by
    intro t ht; dsimp only; rw [hi t ht,hj t ht]
  have hz := even_unique hd he (fun i => by rw [moment_sub hf hg,← h i,← k i,sub_self])
  exact fun t ht => sub_eq_zero.mp (hz t ht)

theorem Represents.recover (h : Represents m v f) (hm : 3 ≤ m)
    (hf : ContinuousOn f heights) (hi : Invariant f) :
    EqOn f (series m 0 v) heights :=
  h.same (series_represents hm v) hf (series_cont hm v) hi (series_invariant _ _)

theorem Represents.uniform (h : Represents m v f) (hm : 3 ≤ m)
    (hf : ContinuousOn f heights) (hi : Invariant f) (t) (ht : t ∈ heights) :
    |f t| ≤ chartBound 0 * ‖v‖ := by
  rw [h.recover hm hf hi ht]
  exact series_bound hm v t ht

theorem Represents.derivative (h : Represents m v f) (hm : 5 ≤ m)
    (hf : ContinuousOn f heights) (hi : Invariant f) (t) (ht : t ∈ strip) :
    HasDerivAt f (series m 1 v t) t :=
  (series_deriv (j := 0) hm v _ ht).congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hx =>
      h.recover (by omega) hf hi hx)

theorem Represents.slope (h : Represents m v f) (hm : 5 ≤ m)
    (hf : ContinuousOn f heights) (hi : Invariant f)
    (hd : ∀ t ∈ strip, HasDerivAt f (g t) t) (t) (ht : t ∈ strip) :
    |g t| ≤ chartBound 1 * ‖v‖ := by
  rw [(hd _ ht).unique (h.derivative hm hf hi _ ht)]
  exact series_bound hm v _ (Ioo_subset_Icc_self ht)

end Vacuum.Fixed.Zonal
