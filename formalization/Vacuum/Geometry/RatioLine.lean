module

public import Vacuum.Geometry.LowRowsControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform incoming line integrals including the boundary rays of
each square. The construction uses the actual signed ratio density
so it does not lose the exceptional set of v or angular values.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.RatioBand

open MeasureTheory Set Round

variable {a b A : ℝ} {n k : ℕ} {f : Scalar} {F : Vec → ℝ} {x : Vec} {t : ℝ}

def segment (a b : ℝ) (x : Vec) := Icc (a*x 1) (b*x 1)

theorem segment_iff (hx : x ∈ strip a b) :
    incomingLine x t ∈ strip a b ↔ t ∈ segment a b x := by
  obtain ⟨hv,_,h₂,h₃⟩ := strip_iff.mp hx
  have hp := zero_lt_one.trans_le hv.1
  rw [strip_iff,incomingLine_point]
  change x 1 ∈ _ ∧ t / x 1 ∈ Icc a b ∧ x 2 ∈ _ ∧ x 3 ∈ _ ↔ _
  simp only [hv,h₂,h₃,true_and,and_true,mem_Icc,segment,le_div_iff₀ hp,div_le_iff₀ hp]

theorem segment_mem (hx : x ∈ strip a b) : x 0 ∈ segment a b x :=
  (segment_iff hx).mp (by simpa)

theorem segment_maps (hx : x ∈ strip a b) : MapsTo (incomingLine x) (segment a b x) (strip a b) :=
  fun _ ht => (segment_iff hx).mpr ht

theorem fiber_eq (F : Vec → ℝ) (hx : x ∈ strip a b) :
    fiber ((strip a b).indicator F) (separate x).2 =
    (segment a b x).indicator (F ∘ incomingLine x) := by
  funext t
  change (strip a b).indicator F (incomingLine x t) = _
  by_cases ht : t ∈ segment a b x
  · rw [indicator_of_mem ((segment_iff hx).mpr ht),indicator_of_mem ht]; rfl
  rw [indicator_of_notMem (mt (segment_iff hx).mp ht),indicator_of_notMem ht]

theorem integral_line (hf : ∀ y ∈ strip a b, ContDiffAt ℝ n f y) (hab : a ≤ b)
    (hk : k+3 ≤ n) (he : (∫ y in strip a b, sumSq n f y) ≤ A) (hx : x ∈ strip a b) :
    IntegrableOn (sumSq k f ∘ incomingLine x) (segment a b x) ∧
    (∫ t in segment a b x, sumSq k f (incomingLine x t)) ≤ 2*(slabCost k*A) := by
  have hv := (strip_iff.mp hx).1
  have hp := zero_lt_one.trans_le hv.1
  have hcont : ContinuousOn (sumSq n f) (strip a b) :=
    fun y hy => (sumSq_cont (hf y hy)).continuousWithinAt
  have hsmall : ContinuousOn (sumSq k f) (strip a b) :=
    fun y hy => (sumSq_cont ((hf y hy).of_le (Nat.cast_le.mpr (by omega)))).continuousWithinAt
  have hline : IntegrableOn (sumSq k f ∘ incomingLine x) (segment a b x) := (hsmall.comp (incomingLine_continuous x).continuousOn
    (segment_maps hx)).integrableOn_compact isCompact_Icc
  let P := (Icc a b).indicator (ratioMass (sumSq n f))
  have hi : Integrable P volume := ((ratioMass_cont hcont).integrableOn_compact
    isCompact_Icc).integrable_indicator measurableSet_Icc
  have hn (s : ℝ) : 0 ≤ P s := indicator_nonneg (fun _ hs =>
    ratioMass_nonneg (fun _ _ => sumSq_nonneg ..) hs) s
  have hu : (∫ t, P (t/x 1)) ≤ 2*A := by
    rw [Measure.integral_comp_div,abs_of_pos hp,smul_eq_mul]
    apply mul_le_mul hv.2 _ (integral_nonneg hn) (by norm_num)
    unfold P
    rw [integral_indicator measurableSet_Icc,
      ratioMass_eq hab (hcont.integrableOn_compact (compact _ _))]
    exact he
  refine ⟨hline,?_⟩
  have hsl := slabCost_nonneg k
  apply le_trans (b:=∫ t in segment a b x, slabCost k * P (t/x 1))
  · apply setIntegral_mono_on hline ((hi.comp_div hp.ne').const_mul _).integrableOn
      measurableSet_Icc
    intro t ht
    have hy := segment_maps hx ht
    have hs : t / x 1 ∈ Icc a b := by
      have hs' := (strip_iff.mp hy).2.1
      rw [incomingLine_point] at hs'
      exact hs'
    unfold P
    rw [indicator_of_mem hs]
    have hb := ratio_bound hf hk hy
    rw [Function.comp_apply]
    rw [incomingLine_point] at hb ⊢
    exact hb
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall fun _ => hn _) (hi.comp_div hp.ne')).trans hu) hsl

end Vacuum.Geometry.Spin.Spherical.Calc.RatioBand
