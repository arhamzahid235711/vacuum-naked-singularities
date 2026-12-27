module

public import Vacuum.Fixed.CurlBilinear
public import Vacuum.Fixed.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric perturbation of the second curl in the conformal labels

This is the full high-order estimate of GC-027c. There is no angular
change of chart in its conclusion.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal

def expBudget (k : ℕ) := 2 * exp (productBound k 1 * 2)

def highBudget (k : ℕ) :=
  productBound k 1 * expBudget k * (2 + 2*pairBudget k 85) + 2*pairBudget k 85

theorem expBudget_nonneg (k : ℕ) : 0 ≤ expBudget k := by unfold expBudget; positivity

theorem highBudget_nonneg (k : ℕ) : 0 ≤ highBudget k := by
  have h₁ := expBudget_nonneg k
  have h₂ := productBound_nonneg k zero_le_one
  have h₃ := pairBudget_nonneg k (by norm_num : (0:ℝ) ≤ 85)
  unfold highBudget
  positivity

variable {k : ℕ} {g : Profile} {z : Twist} {c x : Coeff}

theorem inverse_factor (h : g.Regular) (hg : g.Even) (hc : Represents (k+2) c g.φ)
    (hk : 4 ≤ k) (hδ : ‖c‖ ≤ 1) :
    Estimate k (fun t => exp (-2*g.φ t)-1) (expBudget k * ‖c‖) := by
  have hm : Estimate (k+2) g.φ ‖c‖ := ⟨h.val,hg,c,hc,le_rfl⟩
  apply (((hm.lower_order (by omega : k ≤ k+2)).scale (-2)).exp_sub_one hk).mono
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),expBudget,mul_right_comm (2:ℝ) (exp _)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith) (productBound_nonneg k zero_le_one))) (by positivity)

theorem Target.estimate_roundB (h : Target k x z) : Estimate k z.B (2*‖x‖) :=
  ⟨h.regular.b_cont,(h.regular.even h.odd).2,roundB x,
    h.regular.roundB_represents h.curl,roundB_bound x⟩

theorem Target.estimate_roundA (h : Target k x z) : Estimate (k+2) z.A ‖x‖ :=
  ⟨h.regular.a_cont,(h.regular.even h.odd).1,addMeanZero x,h.curl,(norm_addMeanZero _).le⟩

theorem metric_high (h : g.Regular) (hg : g.Even) (hc : Represents (k+2) c g.φ)
    (hz : Target k x z) (hk : 7 ≤ k) (hδ : ‖c‖ ≤ 1) :
    Estimate k (fun t => g.B z t - z.B t) (highBudget k * ‖c‖ * ‖x‖) := by
  have he := inverse_factor h hg hc (by omega) hδ
  have hh := (profile_correction h hg hc hz hk).scale 2
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have hp := pairBudget_nonneg k (by norm_num : (0:ℝ) ≤ 85)
  have hu : 2*‖x‖+2*(pairBudget k 85*‖c‖*‖x‖) ≤ (2+2*pairBudget k 85)*‖x‖ := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hp) (norm_nonneg x)
    linarith
  have hs := ((he.mul ((hz.estimate_roundB.add hh).mono hu) (by omega)).add hh)
  apply (hs.mono (b := highBudget k * ‖c‖ * ‖x‖)
    (le_of_eq (by unfold highBudget; ring))).congr
  intro t _
  dsimp only [Profile.B,crossB]
  ring

theorem metric_first (h : g.Regular) (hg : g.Even) (hc : Represents (k+2) c g.φ)
    (hz : Target k x z) (hk : 7 ≤ k) :
    Estimate (k+1) (fun t => g.A z t - z.A t) (2 * (pairBudget (k+1) 7 * ‖c‖ * ‖x‖)) := by
  have hh := (profile_gradient h hg hc hz hk).scale 2
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  apply hh.congr
  intro t _
  dsimp only [Profile.A,crossA]
  ring

end Vacuum.Fixed.Zonal
