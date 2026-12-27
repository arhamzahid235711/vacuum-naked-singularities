module

public import Vacuum.Fixed.ModeJet
public import Vacuum.Fixed.Coordinates
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synthesis and differentiation in high Sobolev order

A coefficient with Sobolev weight m can be differentiated j times
in height when m ≥ 2j+3. This elementary sufficient threshold gives
continuity on the whole closed meridian and classical derivatives
on its interior. In particular no individual bound on high angular
derivatives needs to be added to the coefficient ball.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.Zonal

def major (i : ℕ) := 1 / ((i:ℝ)+1)^2
def envelope (j : ℕ) (v : Coeff) (i : ℕ) := (2:ℝ)^(2*j+1) * ‖v‖ * major i
def chartBound (j : ℕ) := (2:ℝ)^(2*j+1) * ∑' i, major i

def term (m j : ℕ) (v : Coeff) (i : ℕ) (t : ℝ) :=
  unweight m v i * dmode (2*i) j t

def series (m j : ℕ) (v : Coeff) (t : ℝ) := ∑' i, term m j v i t

theorem summable_major : Summable major := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
  simpa only [Nat.cast_add,Nat.cast_one] using! h

theorem chartBound_nonneg (j : ℕ) : 0 ≤ chartBound j :=
  mul_nonneg (by positivity) (tsum_nonneg (fun i => by unfold major; positivity))

theorem summable_envelope (j : ℕ) (v : Coeff) : Summable (envelope j v) :=
  summable_major.mul_left _

theorem envelope_sum (j : ℕ) (v : Coeff) : ∑' i, envelope j v i = chartBound j * ‖v‖ := by
  unfold envelope chartBound
  rw [tsum_mul_left]
  ring

variable {m j : ℕ}

private theorem jet_weight (hm : 2*j+3 ≤ m) (i : ℕ) :
    ((↑(2*i:ℕ):ℝ)+1)^(2*j+1) * ((i:ℝ)+1)^2 ≤ (2:ℝ)^(2*j+1) * freq i^m := by
  have hf := freq_pos i
  have hw : (↑(2*i:ℕ):ℝ)+1 ≤ 2 * freq i := by
    push_cast; linarith [one_add_le_freq i]
  calc
    _ ≤ (2*freq i)^(2*j+1) * freq i^2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hw _)
        (pow_le_pow_left₀ (by positivity) (one_add_le_freq i) _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_freq i) hm) (by positivity)

theorem term_bound (hm : 2*j+3 ≤ m) (v : Coeff) (i : ℕ) (t : ℝ) (ht : t ∈ heights) :
    ‖term m j v i t‖ ≤ envelope j v i := by
  have hf := freq_pos i
  rw [term,unweight_apply,norm_mul,norm_mul,norm_inv,Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs (dmode _ _ _)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (norm_coord v i) (by positivity))
    (dmode_bound _ _ _ ht) (abs_nonneg _) (by positivity))
  rw [envelope,major,← mul_div_assoc,mul_one,inv_mul_eq_div,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_comm ((2:ℝ)^_),mul_assoc]
  exact mul_le_mul_of_nonneg_left (jet_weight hm i) (norm_nonneg _)

theorem term_cont (m j : ℕ) (v : Coeff) (i : ℕ) :
    ContinuousOn (term m j v i) heights := (dmode_cont _ _).const_mul _

theorem term_sum (hm : 2*j+3 ≤ m) (v : Coeff) {t : ℝ} (ht : t ∈ heights) :
    Summable (fun i => term m j v i t) :=
  .of_norm_bounded (summable_envelope j v) (fun i => term_bound hm v i t ht)

theorem series_limit (hm : 2*j+3 ≤ m) (v : Coeff) :
    TendstoUniformlyOn (fun s : Finset ℕ => fun t => ∑ i ∈ s, term m j v i t)
      (series m j v) atTop heights :=
  tendstoUniformlyOn_tsum (summable_envelope j v) (term_bound hm v)

theorem series_cont (hm : 2*j+3 ≤ m) (v : Coeff) : ContinuousOn (series m j v) heights :=
  continuousOn_tsum (term_cont m j v) (summable_envelope j v) (term_bound hm v)

theorem series_bound (hm : 2*j+3 ≤ m) (v : Coeff) (t : ℝ) (ht : t ∈ heights) :
    |series m j v t| ≤ chartBound j * ‖v‖ := by
  rw [← Real.norm_eq_abs,← envelope_sum]
  have h := (term_sum hm v ht).norm
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun i => term_bound hm v i t ht) (summable_envelope j v))

theorem series_deriv (hm : 2*(j+1)+3 ≤ m) (v : Coeff) (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (series m j v) (series m (j+1) v t) t := by
  apply hasDerivAt_tsum_of_isPreconnected (g := term m j v) (g' := term m (j+1) v)
    (summable_envelope (j+1) v) isOpen_Ioo isPreconnected_Ioo _ _ ht
    (term_sum (by omega) v (Ioo_subset_Icc_self ht)) ht
  · exact fun _ _ _ => (dmode_derivative _ _ _).const_mul _
  exact fun i y hy => term_bound hm v i y (Ioo_subset_Icc_self hy)

end Vacuum.Fixed.Zonal
