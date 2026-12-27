module

public import Vacuum.Repair.MaskIntegral

/-!
# A quantitative local energy estimate for compact shrinking sections
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure Current (T : ℝ) (p : Space) (R c C : ℝ)
    (E : Spacetime) (P : Index → Spacetime) : Prop where
  smooth : Regular T p R E
  smooth_flux : ∀ k, Regular T p R (P k)
  positive : ∀ z ∈ cyl T p R, 0 ≤ E z
  speed : 0 ≤ c
  causal : ∀ z ∈ cyl T p R, ∀ y : Space, ∑ k, y k * P k z ≤ c * ‖y‖ * E z
  divergence : ∀ z ∈ cyl T p R, td E z ≤ (∑ k, sd k (P k) z) + C * E z

variable {T R c C t a : ℝ} {p : Space} {E : Spacetime} {P : Index → Spacetime}

namespace Current
variable (h : Current T p R c C E P)
include h

lemma pointwise {z : Event} (hz : z ∈ cyl T p R) (ht : 0 ≤ a-c*z.1) :
    td (mask p a c * E) z ≤ (∑ k, sd k (mask p a c * P k) z) + C*(mask p a c * E) z := by
  have hm : SmoothAt (mask p a c) z := (mask_smooth ..).contDiffAt
  have hx := mask_sign (F := fun k => P k z) h.speed ht (h.positive _ hz)
    (h.causal _ hz (z.2-p))
  rw [td_mul hm (h.smooth z hz),Pi.mul_apply]
  calc
    _ ≤ (∑ k, sd k (mask p a c) z * P k z) +
        mask p a c z * ((∑ k, sd k (P k) z) + C * E z) :=
      add_le_add hx (mul_le_mul_of_nonneg_left (h.divergence z hz) (mask_nonneg ..))
    _ = _ := by
      have hd (k : Index) := sd_mul hm (h.smooth_flux k z hz) k
      simp_rw [hd]
      rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
      ring

theorem derivative (ht : |t| < T) (ha : a < R)
    (ht' : 0 ≤ a-c*t) (ht₀ : 0 ≤ t) :
    ∃ v ≤ C * energyIn p a (mask p a c * E) t,
      HasDerivAt (energyIn p a (mask p a c * E)) v t := by
  have hm := h.smooth.masked a c
  refine ⟨_,?_,hm.derivative ht ha⟩
  have hh : a-c*t ≤ a := sub_le_self _ (mul_nonneg h.speed ht₀)
  let F : Index → Scalar := fun k => atTime (sd k (mask p a c * P k)) t
  have hf (k) : IntegrableOn (F k) (closedBall p a) :=
    (((h.smooth_flux k).masked a c).space k).int ht ha
  have hg : IntegrableOn (fun x => ∑ k, F k x) (closedBall p a) :=
    integrable_finsetSum Finset.univ (fun k _ => hf k)
  have he := (hm.int ht ha).const_mul C
  apply (setIntegral_mono_on (hm.time.int ht ha) (hg.add he) measurableSet_closedBall
    (fun x hx => h.pointwise (z := (t,x)) ⟨ht, by
      rw [mem_closedBall,dist_eq_norm] at hx; exact hx.trans_lt ha⟩ ht')).trans
  simp only [Pi.add_apply]
  rw [integral_add hg he,integral_const_mul,integral_finsetSum Finset.univ (fun k _ => hf k)]
  have hz (k) : (∫ x in closedBall p a, F k x) = 0 :=
    (h.smooth_flux k).cancel ht ha ht' hh k
  simp only [hz,Finset.sum_const_zero,zero_add]
  exact le_rfl

end Current


theorem scalar_growth {F : ℝ → ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc (0:ℝ) t, ∃ v ≤ C*F s, HasDerivAt F v s) :
    F t ≤ Real.exp (C*t) * F 0 := by
  let G := fun s => Real.exp (-C*s) * F s
  have hd (s) (hs : s ∈ Icc (0:ℝ) t) : ∃ v ≤ 0, HasDerivAt G v s := by
    obtain ⟨v,hv,he⟩ := h _ hs
    refine ⟨_,?_,(((hasDerivAt_id' s).const_mul (-C)).exp.mul he)⟩
    nlinarith [mul_le_mul_of_nonneg_left hv (Real.exp_pos (-C*s)).le]
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) t)
    (f := G) (fun s hs => (hd s hs).choose_spec.2.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨v,hv,he⟩ := hd s (interior_subset hs)
      rwa [he.deriv])
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show Real.exp (-(C*t))*F t ≤ F 0 by simpa [G] using hh) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]


end Wave
end Vacuum.Repair
