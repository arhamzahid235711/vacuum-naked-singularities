module

public import Vacuum.Geometry.RayForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Three high conormal primitive estimates on either signed side:
averaged incoming, vanishing-trace outgoing and regular transport
from any interior or endpoint cut. The constants do not depend on
ordinary derivatives of a regularization through the front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.SignedRay

open Set MeasureTheory Complex Shell Primitive Filter
open scoped Topology

variable {r : SignedRay} {t b R : ℝ} {n : ℕ} {f : Scalar}

theorem smooth.incoming (h : r.smooth n R f) (hr : 0 < R) (hu : R ≤ 2)
    (ht : t ∈ Icc 0 R) :
    t^(1/3:ℝ) * sumSq n f (r.point t) ≤
      12 * (productConstant n * r.cost R (4/3) n (normal f)) + (8/R) * r.cost R 0 n f := by
  have hs : (-1:ℝ) < 4/3 := by norm_num
  have hh (I : List Slot) (hi : I ∈ bundle n) :=
    (h.curve ((mem_bundle n I).mp hi)).incoming_average hr hu ht
      (h.value_integrable ((mem_bundle n I).mp hi))
      (h.source_integrable ((mem_bundle n I).mp hi) hr.le hs)
  have he := Finset.sum_le_sum hh
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,h.total_value] at he
  rw [sumSq]
  simp only [normSq_eq_norm_sq]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (h.total_source hr.le hs)
    (by norm_num)) le_rfl)

theorem smooth.outgoing (h : r.smooth n R f) (ht : t ∈ Ioc 0 R)
    (hz : ∀ᶠ y in 𝓝 (r.point 0), y 0 = 0 → f y = 0) :
    t^(-(3/2:ℝ)) * sumSq n f (r.point t) ≤
      2/3 * (productConstant n * r.cost R (-(1/2)) n (normal f)) := by
  have hr : 0 ≤ R := (ht.1.trans_le ht.2).le
  have hs : (-1:ℝ) < -(1/2) := by norm_num
  have hh (I : List Slot) (hi : I ∈ bundle n) :
      t^(-(3/2:ℝ)) * normSq (iter I f (r.point t)) ≤
        2/3 * total R (-(1/2)) (r.source (iter I f)) := by
    have hm := (mem_bundle n I).mp hi
    have he := (h.curve hm).outgoing ht.1 ht.2 (h.value hm)
      (h.source_integrable hm hr hs)
    have hp := iter_zero_trace r.point_zero (h 0 (left_mem_Icc.mpr hr))
      (Nat.le_succ_of_le hm) hz
    simpa only [Function.comp_apply,hp,sub_zero,normSq_eq_norm_sq] using he
  rw [sumSq,Finset.mul_sum]
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.total_source hr hs) (by norm_num)

theorem smooth.ordinary (h : r.smooth n R f) (ht : t ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    sumSq n f (r.point t) ≤
      2*R * (productConstant n * r.cost R 0 n (normal f)) + 2 * sumSq n f (r.point b) := by
  have hr := ht.1.trans ht.2
  have hs : (-1:ℝ) < 0 := by norm_num
  have hh (I : List Slot) (hi : I ∈ bundle n) :
      normSq (iter I f (r.point t)) ≤ 2*R * total R 0 (r.source (iter I f)) +
        2 * normSq (iter I f (r.point b)) := by
    have hm := (mem_bundle n I).mp hi
    have hi := h.source_integrable hm hr hs
    have hj := total_nonneg R 0 (r.source (iter I f))
    have hk : ‖iter I f (r.point t)-iter I f (r.point b)‖^2 ≤
        R * total R 0 (r.source (iter I f)) := by
      rcases le_total b t with hbt|htb
      · exact ((h.curve hm).ordinary hb.1 hbt ht.2
          ((h.value hm).mono (Icc_subset_Icc hb.1 ht.2)) hi).trans
          (mul_le_mul_of_nonneg_right (by linarith [ht.2,hb.1]) hj)
      · rw [norm_sub_rev]
        exact ((h.curve hm).ordinary ht.1 htb hb.2
          ((h.value hm).mono (Icc_subset_Icc ht.1 hb.2)) hi).trans
          (mul_le_mul_of_nonneg_right (by linarith [hb.2,ht.1]) hj)
    simp only [normSq_eq_norm_sq]
    linarith only [split_square (iter I f (r.point t)) (iter I f (r.point b)),hk]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.total_source hr hs)
    (mul_nonneg (by norm_num) hr)) le_rfl

end Vacuum.Geometry.Spin.Spherical.Calc.SignedRay
