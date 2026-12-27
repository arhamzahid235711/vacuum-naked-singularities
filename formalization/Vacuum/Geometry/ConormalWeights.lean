module

public import Vacuum.Geometry.RayWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pulling a conormal weight through every derivative. Applied to the
exact weighted coefficients in (9), this step avoids assuming control
of ordinary derivatives of the corresponding unweighted coefficients.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Shell Complex
open scoped Topology

variable {x : Vec} {K : Set Vec} {f : Scalar}

theorem coeff.iter (hf : coeff f) (I : List Slot) : coeff (Calc.iter I f) := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact ih.derivative i

theorem coeff.square (hf : coeff f) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, normSq (f x) ≤ B := by
  have ht : ContinuousOn f K := fun x hx => (hf x (hk hx)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ht
  refine ⟨B^2,sq_nonneg _,fun x hx => ?_⟩
  rw [normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2

theorem coeff.bounded (hf : coeff f) (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, sumSq n f x ≤ C := by
  choose B hB he using fun I => (hf.iter I).square hc hk
  exact ⟨∑ I ∈ bundle n, B I,Finset.sum_nonneg (fun _ _ => hB _),
    fun x hx => Finset.sum_le_sum (fun I _ => he I x hx)⟩

theorem radial_iter (a : ℝ) (I : List Slot) :
    ∃ c : Scalar, coeff c ∧ ∀ x ∈ patch, x 0 ≠ 0 → iter I (radial a) x = c x * radial a x := by
  induction I with
  | nil => exact ⟨fun _ => 1, coeff.constant 1,fun _ _ _ => (one_mul _).symm⟩
  | cons i I ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨_,(hc.derivative i).add (hc.mul (radial_factor_reg a i)),?_⟩
    intro x hx hu
    have hr := (radial_reg (n:=1) a hx hu).differentiableAt one_ne_zero
    have hh : iter I (radial a) =ᶠ[𝓝 x] fun y => c y * radial a y := by
      filter_upwards [patch_open.eventually_mem hx,(continuous_apply 0).continuousAt.eventually_ne hu]
        with y hy hy'
      exact he y hy hy'
    rw [iter,du,D_congr hh,D_product (hc.diff hx) hr,add_mul,mul_assoc]
    exact congrArg (fun z => du i c x * radial a x + c x * z) (radial_step a i hx hu)

theorem radial_sum (n : ℕ) (a : ℝ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, Annular x → sumSq n (radial a) x ≤ C * mag (a+a) x := by
  choose c hc' he using radial_iter a
  choose B hB hb using fun I => (hc' I).square hc hk
  refine ⟨∑ I ∈ bundle n, B I,Finset.sum_nonneg (fun _ _ => hB _),?_⟩
  intro x hx ha
  rw [sumSq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro I _
  rw [he I x ha.inside ha.off,normSq_mul,mag_add ha]
  simp only [radial,normSq_ofReal]
  exact mul_le_mul_of_nonneg_right (hb I x hx)
    (mul_nonneg (mag_nonneg ..) (mag_nonneg ..))

theorem weighted_product (n : ℕ) (a : ℝ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f x, x ∈ K → Annular x → ContDiffAt ℝ n f x →
      sumSq n (fun y => radial a y * f y) x ≤ C * (mag (a+a) x * sumSq n f x) := by
  obtain ⟨B,hB,hb⟩ := radial_sum n a hc hk
  refine ⟨productConstant n*B,mul_nonneg (productConstant_nonneg _) hB,?_⟩
  intro f x hx ha hf
  apply (sumSq_rough (radial_reg a ha.inside ha.off) hf).trans
  rw [mul_assoc,← mul_assoc B]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb x hx ha) (sumSq_nonneg ..)) (productConstant_nonneg _)

theorem unweight (n : ℕ) (a : ℝ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f x, x ∈ K → Annular x → ContDiffAt ℝ n f x →
      sumSq n f x ≤ C * (mag (-(a+a)) x * sumSq n (fun y => radial a y * f y) x) := by
  obtain ⟨C,hC,he⟩ := weighted_product n (-a) hc hk
  refine ⟨C,hC,?_⟩
  intro f x hx ha hf
  have ht : (fun y => radial (-a) y * (radial a y * f y)) =ᶠ[𝓝 x] f := by
    filter_upwards [patch_open.eventually_mem ha.inside,
      (continuous_apply 0).continuousAt.eventually_ne ha.off] with y hy hu
    have hp : 0 < |y 0/y 1| := abs_pos.mpr (div_ne_zero hu hy.2.ne')
    simp only [radial,mag,← mul_assoc,← ofReal_mul,← Real.rpow_add hp,neg_add_cancel,
      Real.rpow_zero,ofReal_one,one_mul]
  have ht' := he (fun y => radial a y * f y) x hx ha ((radial_reg a ha.inside ha.off).mul hf)
  rw [sumSq_congr ht,show -a + -a = -(a+a) by ring] at ht'
  exact ht'

end Vacuum.Geometry.Spin.Spherical.Calc
