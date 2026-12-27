module

public import Vacuum.Repair.Product

/-!
# Shifting spatial weights at a core and on compact support
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair.Weighted

variable {f : Scalar} {m : ℕ} {a α b d K B : ℝ}

lemma weaken (ha : 0 < a) (hd : 0 ≤ d) (hf : Weighted m α (d+b) a K f) :
    Weighted m α b a (K*a^(-d)) f := by
  have hk := hf.nonneg
  refine ⟨by positivity,hf.regular,?_,?_⟩
  · intro w hw x
    have hr := radius_pos ha x
    apply (hf.bound _ hw x).trans
    rw [show -(d+b+(w.length:ℝ)) = -d + -(b+w.length) by ring, Real.rpow_add hr,
      mul_assoc K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha (le_radius a x) (by linarith)) (by positivity)) hk
  intro w hw x y hxy
  have hr := radius_pos ha x
  apply (hf.holder _ hw x y hxy).trans
  rw [show -(d+b+(w.length:ℝ)+α) = -d + -(b+w.length+α) by ring, Real.rpow_add hr,
    mul_right_comm K (a^(-d)), mul_assoc (K*‖x-y‖^α)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos ha (le_radius a x) (by linarith)) (by positivity)) (by positivity)

lemma core_weaken (ha : 0 < a) (hd : 0 ≤ d) (hf : Weighted m α (d+b) a (K*a^d) f) :
    Weighted m α b a K f := by
  have h := hf.weaken ha hd
  rw [mul_assoc K, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one] at h
  exact h

lemma jet_exterior (h : ∀ x : Space, B < radius a x → f x = 0)
    (w : Word) (x : Space) (hx : B < radius a x) : jet w f x = 0 :=
  jet_outside (R := B-a) (fun y hy => h y (by unfold radius; linarith)) w
    (by unfold radius at hx; linarith)

lemma raise (ha : 0 < a) (hd : 0 ≤ d) (hB : 0 < B) (hf : Weighted m α b a K f)
    (h : ∀ x : Space, B < radius a x → f x = 0) :
    Weighted m α (d+b) a (K*(2*B)^d) f := by
  have hk := hf.nonneg
  refine ⟨by positivity,hf.regular,?_,?_⟩
  · intro w hw x
    have hr := radius_pos ha x
    by_cases hh : B < radius a x
    · rw [jet_exterior h w x hh, abs_zero]
      positivity
    apply (hf.bound _ hw x).trans
    rw [show -(b+(w.length:ℝ)) = d + -(d+b+w.length) by ring, Real.rpow_add hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le (by linarith) hd) (by positivity)) hk
  intro w hw x y hxy
  have hr := radius_pos ha x
  by_cases hh : 2*B < radius a x
  · have hy : B < radius a y := by linarith [radius_triangle a x y]
    rw [jet_exterior h w x (by linarith), jet_exterior h w y hy, sub_zero, abs_zero]
    positivity
  apply (hf.holder _ hw x y hxy).trans
  rw [show -(b+(w.length:ℝ)+α) = d + -(d+b+w.length+α) by ring, Real.rpow_add hr,
    mul_right_comm K ((2*B)^d), mul_assoc (K*‖x-y‖^α)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le (by linarith) hd) (by positivity))
    (by positivity)

lemma unweighted (ha : 0 < a) (hb : 0 ≤ b)
    (hf : Weighted m α b a K f) (w : Word) (hw : w.length ≤ m) (x : Space) :
    |jet w f x| ≤ K * a ^ (-(b + (w.length:ℝ))) :=
  (hf.bound w hw x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ha (le_radius a x) (neg_nonpos.mpr (by positivity))) hf.nonneg)

end Vacuum.Repair.Weighted
