module

public import Vacuum.Geometry.StripSobolev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For any nonzero cut, estimate on the radial interval joining it
to the cut with half its signed ratio. In the rescaled parameter
the derivative is exactly t⁻¹ times the conormal field, including
the negative side. This is the fourth direction for the low
pointwise bound on the extreme curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Set Filter Calc

def dyadicPath (s v : ℝ) (z : Point) (t : ℝ) := travel (s/2*t) z v

variable {a b s v t σ : ℝ} {z : Point} {n k : ℕ} {f : Scalar}

theorem dyadic_derivative (s v : ℝ) (z : Point) (t : ℝ) :
    HasDerivAt (dyadicPath s v z) ((s/2*v) • axis 0) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [dyadicPath,travel,place]
  · simpa using ((hasDerivAt_id' t).const_mul (s/2)).mul_const v
  all_goals exact hasDerivAt_const ..

theorem dyadic_unit (s v : ℝ) (z : Point) (ht : t ∈ doubled) :
    UnitDirection (dyadicPath s v z t) ((s/2*v) • axis 0) := by
  have hp := zero_lt_one.trans_le ht.1
  refine ⟨0,0,t⁻¹,0,by rw [abs_of_pos (inv_pos.mpr hp)]; exact inv_le_one_of_one_le₀ ht.1,
    by norm_num,?_⟩
  simp [conormal,dyadicPath,travel,place,smul_smul]
  congr 1
  field_simp

theorem dyadic_segment (ha : a ≤ 0) (hb : 0 ≤ b) (hs : s ∈ Icc a b)
    (ht : t ∈ doubled) : s/2*t ∈ Icc a b := by
  rcases le_total 0 s with h|h
  · exact ⟨ha.trans (mul_nonneg (by positivity) (zero_le_one.trans ht.1)),
      (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ s/2)).trans (by linarith [hs.2])⟩
  exact ⟨le_trans (by linarith [hs.1] : a ≤ s/2*2)
    (mul_le_mul_of_nonpos_left ht.2 (by linarith)),
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (zero_le_one.trans ht.1)).trans hb⟩

theorem dyadic_weight (hσ : 0 ≤ σ) (s : ℝ) (ht : t ∈ doubled) :
    |s| ^ σ ≤ 2^σ * |s/2*t|^σ := by
  rw [← Real.mul_rpow (by norm_num) (abs_nonneg _),abs_mul,abs_div,abs_of_pos
    (zero_lt_one.trans_le ht.1),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow (abs_nonneg _) _ hσ
  linarith only [mul_le_mul_of_nonneg_left ht.1 (abs_nonneg s)]

theorem dyadic_average (ha : a ≤ 0) (hb : 0 ≤ b) (hs : s ∈ Icc a b)
    (hv : v ∈ doubled) (hz : z ∈ disk)
    (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ (↑(k+1:ℕ)) f y) :
    sumSq k f (travel s z v) ≤ oneCost k *
      ∫ t in doubled, sumSq (k+1) f (dyadicPath s v z t) := by
  have he := path_sobolev (fun t _ => dyadic_derivative s v z t)
    (fun t ht => dyadic_unit s v z ht)
    (fun t ht => hf _ (travel_mem (dyadic_segment ha hb hs ht) hv hz))
    (by norm_num) (right_mem_Icc.mpr (by norm_num)) (Nat.lt_succ_self k)
  simpa only [dyadicPath,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using he

theorem dyadic_mass {P : ℝ → ℝ} (hp : ContinuousOn P (Icc a b))
    (hn : ∀ y ∈ Icc a b, 0 ≤ P y) (ha : a ≤ 0) (hb : 0 ≤ b) (hs : s ∈ Icc a b)
    (h₀ : s ≠ 0) :
    |s| * (∫ t in doubled, P (s/2*t)) ≤ 2 * ∫ y in Icc a b, P y := by
  let Q := (Icc a b).indicator P
  have hi : Integrable Q volume :=
    (hp.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have he : (∫ t in doubled, P (s/2*t)) ≤ ∫ t : ℝ, Q (t/(2/s)) := by
    apply le_trans _ (setIntegral_le_integral (s:=doubled)
      (hi.comp_div (div_ne_zero (by norm_num : (2:ℝ) ≠ 0) h₀))
      (Eventually.of_forall fun t => indicator_nonneg hn _))
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [Q]
    rw [show t/(2/s) = s/2*t by field_simp,indicator_of_mem (dyadic_segment ha hb hs ht)]
  rw [Measure.integral_comp_div,smul_eq_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    show (∫ y, Q y) = _ from integral_indicator measurableSet_Icc] at he
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ (abs_pos.mpr h₀).ne'])

end Vacuum.Geometry.Spin.Spherical.Round
