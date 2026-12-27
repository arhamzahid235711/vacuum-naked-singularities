module

public import Vacuum.Geometry.SignedRay
public import Vacuum.Geometry.RecoveryInputs
public import Vacuum.Geometry.ShellFront
import Mathlib.Tactic.Ring

/-!
Sum of squared ray derivatives with the same weight on every
commuted equation. The source budget contains only conormal
derivatives of the ordinary affine derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.SignedRay

open Set MeasureTheory Complex Shell Primitive

def cost (r : SignedRay) (R σ : ℝ) (n : ℕ) (f : Scalar) :=
  ∫ t in Icc 0 R, t^σ * sumSq n f (r.point t)

variable {r : SignedRay} {R σ : ℝ} {n : ℕ} {I : List Slot} {f : Scalar}

theorem cost_nonneg (r : SignedRay) (R σ : ℝ) (n : ℕ) (f : Scalar) :
    0 ≤ r.cost R σ n f :=
  setIntegral_nonneg measurableSet_Icc fun _ ht =>
    mul_nonneg (Real.rpow_nonneg ht.1 _) (sumSq_nonneg ..)

theorem weight_integrable (hr : 0 ≤ R) (hs : -1 < σ) :
    IntegrableOn (fun t : ℝ => t^σ) (Icc 0 R) := by
  have hh := (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mp
    (abs_rpow_integrable hs 0 R)
  exact hh.congr_fun (fun t ht => by simp only [abs_of_nonneg ht.1]) measurableSet_Icc

theorem smooth.value_integrable (h : r.smooth n R f) (hi : I.length ≤ n) :
    IntegrableOn (fun t => ‖(iter I f ∘ r.point) t‖^2) (Icc 0 R) :=
  ((h.value hi).norm.pow 2).integrableOn_compact isCompact_Icc

theorem smooth.source_integrable (h : r.smooth n R f) (hi : I.length ≤ n)
    (hr : 0 ≤ R) (hs : -1 < σ) :
    IntegrableOn (energy σ (r.source (iter I f))) (Icc 0 R) :=
  (weight_integrable hr hs).mul_continuousOn ((h.gradient hi).norm.pow 2) isCompact_Icc

theorem smooth.normal_integrable (h : r.smooth n R f) (hr : 0 ≤ R) (hs : -1 < σ) :
    IntegrableOn (fun t => t^σ * sumSq n (normal f) (r.point t)) (Icc 0 R) := by
  apply (weight_integrable hr hs).mul_continuousOn _ isCompact_Icc
  intro t ht
  exact ((sumSq_cont (normal_reg (h t ht) (n:=n) (by omega))).comp
    r.point_continuous.continuousAt).continuousWithinAt

theorem smooth.total_value (h : r.smooth n R f) :
    (∑ I ∈ bundle n, ∫ t in Icc 0 R, ‖(iter I f ∘ r.point) t‖^2) = r.cost R 0 n f := by
  have he (I : List Slot) (hi : I ∈ bundle n) := h.value_integrable ((mem_bundle n I).mp hi)
  rw [← integral_finsetSum (bundle n) he]
  simp only [cost,Real.rpow_zero,one_mul,sumSq,Function.comp_apply,normSq_eq_norm_sq]

theorem smooth.total_source (h : r.smooth n R f) (hr : 0 ≤ R) (hs : -1 < σ) :
    (∑ I ∈ bundle n, total R σ (r.source (iter I f))) ≤
      productConstant n * r.cost R σ n (normal f) := by
  have he (I : List Slot) (hi : I ∈ bundle n) :=
    h.source_integrable ((mem_bundle n I).mp hi) hr hs
  unfold total cost
  rw [← integral_finsetSum (bundle n) he,← integral_const_mul]
  apply setIntegral_mono_on (integrable_finsetSum _ he)
    ((h.normal_integrable hr hs).const_mul _) measurableSet_Icc
  intro t ht
  simp only [energy,source_norm,← Finset.mul_sum]
  rw [mul_left_comm (productConstant n)]
  exact mul_le_mul_of_nonneg_left (normal_sum_le (h t ht)) (Real.rpow_nonneg ht.1 _)

end Vacuum.Geometry.Spin.Spherical.Calc.SignedRay
