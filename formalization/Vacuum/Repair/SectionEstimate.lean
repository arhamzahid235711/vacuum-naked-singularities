module

public import Vacuum.Repair.SectionEnergy

/-!
# A two-sided local L² estimate with constants uniform over the centre
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {c T R M t a b τ e : ℝ} {p : Space}
    {Y : Column ι} {A : Coefficients ι}

lemma component_weighted (h : ∀ i, Regular T p R (Y i))
    (hb : 0 ≤ b) (ha : b+c*τ < a) (hR : a < R)
    (hc : 0 ≤ c) (ht₀ : 0 ≤ t) (ht : t ≤ τ) (hT : τ < T) (i : ι) :
    innerWeight a b c τ * sectionSquare p b (atTime (Y i) t) ≤
      energyIn p a (mask p a c * density Y) t := by
  have hi : |t| < T := by rw [abs_of_nonneg ht₀]; exact ht.trans_lt hT
  have hl : b ≤ a := by linarith [mul_nonneg hc (ht₀.trans ht)]
  have hd : Regular T p R (density Y) :=
    fun z hz => density_smooth (fun i => h i z hz)
  have hw := hd.masked a c
  have hf := ((h i).mul (h i)).int hi (hl.trans_lt hR)
  rw [sectionSquare,← integral_const_mul]
  apply (setIntegral_mono_on (hf.const_mul _) (hw.int hi (hl.trans_lt hR))
    measurableSet_closedBall ?_).trans
  · exact setIntegral_mono_set (hw.int hi hR)
      (Filter.Eventually.of_forall fun _ => mul_nonneg (mask_nonneg ..) (total_nonneg _))
      (Filter.Eventually.of_forall fun _ hx => closedBall_subset_closedBall hl hx)
  intro x hx
  exact mul_le_mul (innerWeight_le hb ha hc ht hx)
    (component_le_total (evaluate Y (t,x)) i) (mul_self_nonneg _) (mask_nonneg ..)

def sectionCost (ι : Type*) [Fintype ι] (a b c τ M : ℝ) :=
  (Real.exp (errorCost ι M*τ)*initialVolume ι a) / innerWeight a b c τ

lemma sectionCost_nonneg (ι : Type*) [Fintype ι] (a b c τ M : ℝ) :
    0 ≤ sectionCost ι a b c τ M :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (initialVolume_nonneg ..)) (expNegInvGlue.nonneg _)

namespace LinearPatch
variable (h : LinearPatch T p R c M A Y)
include h


theorem forward_bound (hb : 0 ≤ b) (ha : b+c*τ < a) (hR : a < R)
    (ht₀ : 0 ≤ t) (ht : t ≤ τ) (hT : τ < T)
    (he : ∀ x, ‖x-p‖ < R → ∀ i, |Y i (0,x)| ≤ e) (i : ι) :
    sectionSquare p b (atTime (Y i) t) ≤ sectionCost ι a b c τ M * e^2 := by
  have hm : 0 ≤ errorCost ι M := by
    have hp := h.nonneg
    unfold errorCost matrixCost
    positivity
  have hh := component_weighted h.regular hb ha hR h.speed ht₀ ht hT i
  have hg := h.current.estimate ht₀ (ht.trans_lt hT) hR
    (by linarith [mul_le_mul_of_nonneg_left ht h.speed])
  have hi := energy_initial h.regular ((ht₀.trans ht).trans_lt hT) hR he c
  rw [sectionCost,div_mul_eq_mul_div,le_div_iff₀ (innerWeight_pos hb ha),mul_comm,
    mul_assoc]
  exact (hh.trans hg).trans ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hm))
      (mul_nonneg (initialVolume_nonneg ..) (sq_nonneg _))))

theorem both_bound (hb : 0 ≤ b) (ha : b+c*τ < a) (hR : a < R)
    (ht : |t| ≤ τ) (hT : τ < T)
    (he : ∀ x, ‖x-p‖ < R → ∀ i, |Y i (0,x)| ≤ e) (i : ι) :
    sectionSquare p b (atTime (Y i) t) ≤ sectionCost ι a b c τ M * e^2 := by
  rcases le_total 0 t with hu|hu
  · rw [abs_of_nonneg hu] at ht
    exact h.forward_bound hb ha hR hu ht hT he i
  rw [abs_of_nonpos hu] at ht
  have hh := h.reverse.forward_bound hb ha hR (neg_nonneg.mpr hu) ht hT
    (e:=e) (fun x hx j => by simpa [reverseColumn,backwards,reflect] using he x hx j) i
  have heq : atTime (reverseColumn Y i) (-t) = atTime (Y i) t := by
    funext x
    simp [atTime,reverseColumn,backwards,reflect]
  rwa [heq] at hh

end LinearPatch


end Wave
end Vacuum.Repair
