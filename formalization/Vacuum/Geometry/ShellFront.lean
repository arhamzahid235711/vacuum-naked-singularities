module

public import Vacuum.Geometry.ShellJet
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
The actual non-smooth multiplier through s=0. This establishes a
one-dimensional product rule in integral form, with no jump term.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Set Real MeasureTheory

theorem signed_continuous {p : ℝ} (hp : 0 < p) :
    Continuous (fun s : ℝ => side s * |s| ^ p) := by
  have he : (fun s : ℝ => side s * |s| ^ p) =
      fun s => if 0 ≤ s then |s| ^ p else -(|s| ^ p) := by
    funext s
    rcases lt_or_ge s 0 with h|h
    · simp [side,h,h.not_ge]
    · simp [side,h,h.not_gt]
  rw [he]
  have hc : Continuous (fun s : ℝ => |s| ^ p) :=
    continuous_id.abs.rpow_const fun _ => Or.inr hp.le
  apply hc.if_le hc.neg continuous_const continuous_id
  intro x hx
  change 0 = x at hx
  subst x
  simp [zero_rpow hp.ne']

theorem continuous_H : Continuous H := by
  have he (s : ℝ) : s * singular s = side s * |s| ^ (1/2:ℝ) := by
    by_cases hs : s = 0
    · simp [hs,zero_rpow]
    · have hp := Real.rpow_add_one (abs_ne_zero.mpr hs) (-(1/2))
      rw [show (-(1/2:ℝ))+1 = 1/2 by norm_num] at hp
      rw [hp,singular,show side s * (|s| ^ (-(1/2):ℝ)*|s|) =
        side s * |s| * |s| ^ (-(1/2):ℝ) by ring]
      have h : side s * |s| = s := by
        unfold side
        split
        · rename_i hn; rw [abs_of_neg hn]; ring
        · rename_i hn; rw [abs_of_nonneg (le_of_not_gt hn),one_mul]
      rw [h]
  unfold H
  simp only [he]
  exact continuous_const.sub ((signed_continuous (by norm_num : (0:ℝ)<1/2)).div_const _)

theorem continuous_power : Continuous power :=
  continuous_id.abs.rpow_const fun _ => Or.inr (by norm_num)

theorem continuous_dPower : Continuous dPower := by
  have he : dPower = (fun s => (4/3) * (side s * |s| ^ (1/3:ℝ))) := by
    funext s; unfold dPower; ring
  rw [he]
  exact continuous_const.mul (signed_continuous (by norm_num : (0:ℝ)<1/3))

theorem abs_rpow_integrable {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ p) volume a b := by
  have ha (t : ℝ) : IntervalIntegrable (fun s : ℝ => |s| ^ p) volume 0 t := by
    rcases le_total 0 t with h|h
    · refine IntervalIntegrable.congr ?_
        (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=t) hp)
      rw [uIoc_of_le h]
      exact fun s hs => by simp [abs_of_pos hs.1]
    · have h₀ : IntervalIntegrable (fun s : ℝ => (-s)^p) volume 0 t := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=-t) hp).comp_sub_left 0
      refine IntervalIntegrable.congr ?_ h₀
      rw [uIoc_of_ge h]
      exact fun s hs => by simp [abs_of_nonpos hs.2]
  exact (ha a).symm.trans (ha b)

theorem dH_integrable (a b : ℝ) : IntervalIntegrable dH volume a b :=
  (abs_rpow_integrable (by norm_num : (-1:ℝ) < -(1/2)) a b).neg.div_const 64

namespace Cutoff

variable (C : Cutoff)

theorem k_continuous (i : Slot) : Continuous (fun s => C.k s i) := by
  have hc := C.smooth.continuous
  have hp := continuous_power
  fin_cases i <;> simp [k,conformal,increment,bump] <;> fun_prop

theorem dk_continuous (i : Slot) : Continuous (fun s => C.dk s i) := by
  have hc := C.smooth.continuous
  have hd := C.smooth.continuous_deriv (by simp)
  have hp := continuous_power
  have hq := continuous_dPower
  fin_cases i <;> simp [dk,derivative,bump] <;> fun_prop

theorem F_continuous (i : Slot) : Continuous (fun s => C.F s i) :=
  continuous_H.mul (C.k_continuous i)

theorem dF_integrable (i : Slot) (a b : ℝ) :
    IntervalIntegrable (fun s => C.dF s i) volume a b :=
  ((dH_integrable a b).mul_continuousOn (C.k_continuous i).continuousOn).add
    ((continuous_H.mul (C.dk_continuous i)).intervalIntegrable a b)

theorem product_rule (i : Slot) {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ s in a..b, C.dF s i * f s + C.F s i * f' s) = C.F b i*f b - C.F a i*f a := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hint (a b : ℝ) : IntervalIntegrable
      (fun s => C.dF s i*f s+C.F s i*f' s) volume a b :=
    ((C.dF_integrable i a b).mul_continuousOn hc.continuousOn).add
      (((C.F_continuous i).mul hf').intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a 0) (hint 0 b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun s => C.F s i*f s)
      ha ((C.F_continuous i).mul hc).continuousOn
      (fun s hs => (C.F_deriv hs.2.ne i).fun_mul (hf s)) (hint a 0),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun s => C.F s i*f s)
      hb ((C.F_continuous i).mul hc).continuousOn
      (fun s hs => (C.F_deriv hs.1.ne' i).fun_mul (hf s)) (hint 0 b)]
  ring

end Cutoff
end Vacuum.Geometry.Spin.Shell
