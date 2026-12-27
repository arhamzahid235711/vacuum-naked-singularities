module

public import Vacuum.Repair.EnergyCurrent

/-!
# The domain of dependence for smooth local currents
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {T R c C t a : ℝ} {p : Space} {E : Spacetime} {P : Index → Spacetime}

namespace Current
variable (h : Current T p R c C E P)
include h

theorem estimate (ht₀ : 0 ≤ t) (ht : t < T) (ha : a < R) (hct : c*t ≤ a) :
    energyIn p a (mask p a c * E) t ≤
      Real.exp (C*t) * energyIn p a (mask p a c * E) 0 := by
  apply scalar_growth ht₀
  intro s hs
  exact h.derivative (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt ht)
    ha (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hs.2 h.speed).trans hct)) hs.1

lemma vanishes (ht₀ : 0 ≤ t) (ht : t < T) (ha : a < R) (hct : c*t ≤ a)
    (he : ∀ x, ‖x-p‖ < R → E (0,x) = 0) :
    atTime (mask p a c * E) t = 0 := by
  have hi : |t| < T := by rwa [abs_of_nonneg ht₀]
  have hm := h.smooth.test hi ha (sub_nonneg.mpr hct) (sub_le_self _ (mul_nonneg h.speed ht₀))
  have hz : energyIn p a (mask p a c * E) 0 = 0 := by
    unfold energyIn
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    simp [he x (hx.trans_lt ha)]
  have hn : 0 ≤ atTime (mask p a c * E) t := by
    intro x
    by_cases hx : x ∈ closedBall p a
    · rw [mem_closedBall,dist_eq_norm] at hx
      exact mul_nonneg (mask_nonneg ..) (h.positive (t,x) ⟨hi,hx.trans_lt ha⟩)
    exact (mask_zero_region E (p:=p) (sub_nonneg.mpr hct)
      (sub_le_self _ (mul_nonneg h.speed ht₀)) hx).eq_of_nhds.ge
  apply (Continuous.ae_eq_iff_eq volume hm.smooth.continuous continuous_const).mp
  apply (integral_eq_zero_iff_of_nonneg hn
    (hm.smooth.continuous.integrable_of_hasCompactSupport hm.compact)).mp
  apply le_antisymm _ (integral_nonneg hn)
  have hb := h.estimate ht₀ ht ha hct
  rw [hz,mul_zero] at hb
  unfold energyIn at hb
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hb
  · exact hb
  intro x hx
  exact (mask_zero_region E (p:=p) (sub_nonneg.mpr hct)
    (sub_le_self _ (mul_nonneg h.speed ht₀)) hx).eq_of_nhds

theorem domain (ht₀ : 0 ≤ t) (ht : t < T) {x : Space} (hx : ‖x-p‖ + c*t < R)
    (he : ∀ y, ‖y-p‖ < R → E (0,y) = 0) :
    E (t,x) = 0 := by
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  have hz := h.vanishes ht₀ ht hb' (by linarith [norm_nonneg (x-p)]) he
  have hp := mask_inside (z := (t,x)) (p := p) (a := b) (c := c) (by dsimp;linarith)
  exact (mul_eq_zero.mp (congrFun hz x)).resolve_left hp.ne'

end Current


end Wave
end Vacuum.Repair
