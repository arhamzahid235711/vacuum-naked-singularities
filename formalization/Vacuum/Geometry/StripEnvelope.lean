module

public import Vacuum.Geometry.StripDensity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A v-uniform envelope for weighted conormal words, with u integral
after angular supremum. The measure of the ratio interval enters
only through the true physical spacetime integral.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Set Filter Calc

variable {F : Vec → ℝ} {P : ℝ → ℝ} {a b u v s A : ℝ}

def liftRatio (P : ℝ → ℝ) (v u : ℝ) := doubled.indicator (fun t => P (u/t)) v

theorem lift_ratio_bound (hm : Measurable P) (hn : ∀ s, 0 ≤ P s) (hi : Integrable P volume)
    (he : (∫ s, P s) ≤ A) : MixedLow (liftRatio P) (2*A) := by
  have hh : 0 ≤ A := (integral_nonneg hn).trans he
  refine ⟨?_,fun _ _ => indicator_nonneg (fun _ _ => hn _) _,by positivity,?_⟩
  · have hEq : Function.uncurry (liftRatio P) =
        (Prod.fst ⁻¹' doubled).indicator (fun z : ℝ × ℝ => P (z.2/z.1)) := by
      funext p
      simp [Function.uncurry,liftRatio,indicator]
    rw [hEq]
    exact (hm.comp (measurable_snd.div measurable_fst)).indicator
      (measurable_fst measurableSet_Icc)
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ doubled
  · have hp := zero_lt_one.trans_le ht.1
    have ht' : liftRatio P t = fun u => P (u/t) := funext fun _ => indicator_of_mem ht _
    rw [ht']
    refine ⟨hi.comp_div hp.ne',?_⟩
    rw [Measure.integral_comp_div,abs_of_pos hp,smul_eq_mul]
    exact mul_le_mul ht.2 he (integral_nonneg hn) (by norm_num)
  have ht' : liftRatio P t = fun _ => 0 := funext fun _ => indicator_of_notMem ht _
  rw [ht']
  exact ⟨integrable_zero ..,by simp [hh]⟩

def ratioEnvelope (a b : ℝ) (F : Vec → ℝ) (k : ℕ) :=
  liftRatio ((Icc a b).indicator (fun s => slabCost k * ratioMass F s))

theorem ratio_envelope (hf : ContinuousOn F (RatioBand.strip a b))
    (hn : ∀ x ∈ RatioBand.strip a b, 0 ≤ F x) (hab : a ≤ b) (k : ℕ)
    (he : (∫ x in RatioBand.strip a b, F x) ≤ A) :
    MixedLow (ratioEnvelope a b F k) (2*(slabCost k*A)) := by
  classical
  have ht := slabCost_nonneg k
  have hc : ContinuousOn (fun s => slabCost k * ratioMass F s) (Icc a b) :=
    continuousOn_const.mul (ratioMass_cont hf)
  apply lift_ratio_bound
  · have heq (g : ℝ → ℝ) : (Icc a b).indicator g = (Icc a b).piecewise g (fun _ => 0) := by
      ext t
      by_cases ht : t ∈ Icc a b <;> simp [ht]
    rw [heq]
    exact hc.measurable_piecewise continuousOn_const measurableSet_Icc
  · exact fun _ => indicator_nonneg (fun _ hs => mul_nonneg ht (ratioMass_nonneg hn hs)) _
  · exact (hc.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  rw [integral_indicator measurableSet_Icc,integral_const_mul,
    ratioMass_eq hab (hf.integrableOn_compact (RatioBand.compact a b))]
  exact mul_le_mul_of_nonneg_left he ht

theorem ratioEnvelope_eq (F : Vec → ℝ) (k : ℕ) (hv : v ∈ doubled) (hs : u/v ∈ Icc a b) :
    ratioEnvelope a b F k v u = slabCost k * ratioMass F (u/v) := by
  rw [ratioEnvelope,liftRatio,indicator_of_mem hv,indicator_of_mem hs]

end Vacuum.Geometry.Spin.Spherical.Round
