module

public import Vacuum.Repair.Cylinder

/-!
# A differentiable weight for balls shrinking at a prescribed signal speed
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def barrier (p : Space) (a c : ℝ) (z : Event) : ℝ :=
  (a-c*z.1)^2 - ‖z.2-p‖^2

def mask (p : Space) (a c : ℝ) (z : Event) := expNegInvGlue (barrier p a c z)

def gradientSize (p : Space) (a c : ℝ) (z : Event) :=
  2 * (barrier p a c z)⁻¹ ^ 2 * mask p a c z

variable {p : Space} {a c : ℝ} {z : Event}

lemma mask_nonneg (p : Space) (a c : ℝ) (z : Event) : 0 ≤ mask p a c z :=
  expNegInvGlue.nonneg _

lemma mask_inside (h : ‖z.2-p‖ < a-c*z.1) : 0 < mask p a c z :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide)))

lemma mask_outside (h : 0 ≤ a-c*z.1) (hx : a-c*z.1 ≤ ‖z.2-p‖) : mask p a c z = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ h hx _))

lemma gradientSize_nonneg (p : Space) (a c : ℝ) (z : Event) :
    0 ≤ gradientSize p a c z :=
  mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mask_nonneg ..)

lemma mask_smooth (p : Space) (a c : ℝ) : ContDiff ℝ ∞ (mask p a c) := by
  have h : ContDiff ℝ ∞ (barrier p a c) :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).pow 2).sub
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))
  exact expNegInvGlue.contDiff.comp h

lemma glue_derivative (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹^2 * expNegInvGlue t) t := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

lemma td_mask (p : Space) (a c : ℝ) (z : Event) :
    td (mask p a c) z = -gradientSize p a c z * (a-c*z.1) * c := by
  have h := (((hasDerivAt_id' z.1).const_mul c).const_sub a).pow 2
  have h' := (h.sub_const (‖z.2-p‖^2))
  have he := (glue_derivative _).comp z.1 h'
  unfold td
  rw [show (fun t => mask p a c (t,z.2)) =
    expNegInvGlue ∘ (fun t => (a-c*t)^2-‖z.2-p‖^2) from rfl]
  erw [he.deriv]
  simp [gradientSize,mask,barrier]
  ring

lemma sd_mask (p : Space) (a c : ℝ) (z : Event) (k : Index) :
    sd k (mask p a c) z = -gradientSize p a c z * (z.2-p) k := by
  have h := (hasStrictFDerivAt_norm_sq (z.2-p)).hasFDerivAt.comp
    (f := fun x => x-p) z.2 ((hasFDerivAt_id z.2).sub_const p)
  have h' := h.const_sub ((a-c*z.1)^2)
  have he := (glue_derivative _).comp_hasFDerivAt z.2 h'
  change fderiv ℝ (expNegInvGlue ∘ (fun x => (a-c*z.1)^2-‖x-p‖^2)) z.2 (axis k) = _
  erw [he.fderiv]
  simp [gradientSize,mask,barrier,axis,EuclideanSpace.inner_single_right]
  ring

theorem mask_sign {e : ℝ} {F : Shift} (hc : 0 ≤ c) (ht : 0 ≤ a-c*z.1) (he : 0 ≤ e)
    (hv : ∑ k, (z.2-p) k * F k ≤ c * ‖z.2-p‖ * e) :
    td (mask p a c) z * e ≤ ∑ k, sd k (mask p a c) z * F k := by
  simp_rw [td_mask,sd_mask,mul_assoc (-(gradientSize _ _ _ _)),← Finset.mul_sum]
  by_cases hx : ‖z.2-p‖ ≤ a-c*z.1
  · apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (gradientSize_nonneg ..))
    exact hv.trans (by rw [mul_comm c]; gcongr)
  have hg : gradientSize p a c z = 0 := by
    rw [gradientSize,mask_outside ht (not_le.mp hx).le,mul_zero]
  simp [hg]


end Wave
end Vacuum.Repair
