module

public import Vacuum.Cap.DyadicSelection

/-!
# A relative modulus at the front of a closed shell

The path x+t²(y−x) stays in the same shell at angular edges and
end cuts. For the comparison it suffices to majorize the exponent
−1/3 by −1/2 on this unit range. The square parametrization then
cancels the derivative singularity.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Fringe

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

variable {x y : Vec} {A t u D₀ a : ℝ} {f : Vec → ℝ}

theorem shell_iff :
    x ∈ working ↔ x 1 ∈ Icc (1:ℝ) 2 ∧ x 0 ∈ Icc 0 (x 1/5) ∧
      x 2 ∈ Icc (-1:ℝ) 1 ∧ x 3 ∈ Icc (-1:ℝ) 1 := by
  rw [working,RatioBand.strip_iff]
  refine and_congr_right fun hv => and_congr_left' ?_
  have hp := zero_lt_one.trans_le hv.1
  rw [mem_Icc,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,zero_mul]
  rw [one_div,inv_mul_eq_div]

theorem path (hx : x ∈ working) (hy : y ∈ working) (ht : t ∈ Icc (0:ℝ) 1) :
    x + t^2 • (y-x) ∈ working := by
  rw [shell_iff] at hx hy ⊢
  have ht' : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  have hq : 0 ≤ t^2 := sq_nonneg t
  have stable {a b p q : ℝ} (hp : p ∈ Icc a b) (hq' : q ∈ Icc a b) :
      p+t^2*(q-p) ∈ Icc a b := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hp.1 ht',mul_le_mul_of_nonneg_left hq'.1 hq]
    linarith only [mul_le_mul_of_nonneg_left hp.2 ht',mul_le_mul_of_nonneg_left hq'.2 hq]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  refine ⟨stable hx.1 hy.1,⟨?_,?_⟩,stable hx.2.2.1 hy.2.2.1,stable hx.2.2.2 hy.2.2.2⟩
  · linarith only [mul_nonneg ht' hx.2.1.1,mul_nonneg hq hy.2.1.1]
  linarith only [mul_le_mul_of_nonneg_left hx.2.1.2 ht',
    mul_le_mul_of_nonneg_left hy.2.1.2 hq]

theorem canceled (ht : 0 < t) (hu : 0 < u) (hs : t^2*u ≤ 1) :
    t*u * (t^2*u)^(-1/3:ℝ) ≤ Real.sqrt u := by
  have hp : 0 < t^2*u := by positivity
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hs (show -(1/2:ℝ) ≤ -1/3 by norm_num))
    (show 0 ≤ t*u by positivity)).trans_eq ?_
  rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
  field_simp
  exact (Real.sq_sqrt hu.le).symm

theorem factor (ha : 0 ≤ A) (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hd : u ≤ D₀)
    (hb : t^2*u ≠ 0 → |a| ≤ A*(1+|t^2*u|^(-1/3:ℝ))) :
    |(2*t)*u*a| ≤ 2*A*(D₀+Real.sqrt u) := by
  have h₀ := hu.1
  have h₁ := ht.1
  have hh := h₀.trans hd
  rcases h₀.eq_or_lt with he|hp
  · simp only [← he,mul_zero,zero_mul,abs_zero,Real.sqrt_zero,add_zero]
    positivity
  rcases h₁.eq_or_lt with he|hq
  · simp only [← he,mul_zero,zero_mul,abs_zero]
    positivity
  have hs : t^2*u ≤ 1 := (mul_le_of_le_one_left hu.1 (pow_le_one₀ ht.1 ht.2)).trans hu.2
  have hc := hb (by positivity)
  rw [abs_of_pos (show 0 < t^2*u by positivity)] at hc
  rw [abs_mul,abs_of_pos (show 0 < 2*t*u by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  have hv := (mul_le_of_le_one_left hu.1 ht.2).trans hd
  linarith only [mul_le_mul_of_nonneg_left ((add_le_add hv (canceled hq hp hs))) ha]

theorem gradient (hx : x 0 = 0) (hy : y ∈ working) (ha : 0 ≤ A)
    (ht : t ∈ Icc (0:ℝ) 1) (hf : Radial f x A (x + t^2 • (y-x))) :
    ‖fderiv ℝ f (x + t^2 • (y-x)) ((2*t) • (y-x))‖ ≤
      8*A*(dist x y + Real.sqrt (y 0)) := by
  let z := x + t^2 • (y-x)
  have hu := shell_iff.mp hy
  have hv : y 0 ∈ Icc (0:ℝ) 1 := ⟨hu.2.1.1,by linarith [hu.2.1.2,hu.1.2]⟩
  have hz : z 0 = t^2 * y 0 := by simp [z,hx]
  let v := (2*t) • (y-x)
  have he (i : Slot) : |v i * D (axis i) f z| ≤ 2*A*(dist x y + Real.sqrt (y 0)) := by
    have hi : |y i-x i| ≤ dist x y := by
      rw [dist_eq_norm_sub']
      exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (y-x) i)
    simp only [v,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    by_cases hh : i = 0
    · subst i
      rw [hx,sub_zero] at hi ⊢
      rw [abs_of_nonneg hv.1] at hi
      apply factor ha ht hv hi
      intro hq
      have hp : z 0 ≠ 0 := by rwa [hz]
      have hn : Normal f A z := hf.normal hx
      exact (show _ from by simpa only [hz] using hn hp)
    have h₂ : |2*t| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    rw [abs_mul,abs_mul]
    have hp := mul_le_mul (mul_le_mul h₂ hi (abs_nonneg _) (by norm_num))
      (hf.usual _ (.inl hh)) (abs_nonneg _) (by positivity)
    linarith only [hp,mul_nonneg ha (Real.sqrt_nonneg (y 0))]
  change ‖D v f z‖ ≤ _
  rw [Estimate.expand,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  simp
  linarith

theorem oscillate (hx : x ∈ working) (h₀ : x 0 = 0) (hy : y ∈ working)
    (ha : 0 ≤ A) (hf : ∀ z ∈ working, Radial f x A z) :
    dist (f x) (f y) ≤ 8*A*(dist x y + Real.sqrt (y 0)) := by
  let γ : ℝ → Vec := fun u => x + u^2 • (y-x)
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ u) ((2*u) • (y-x))) (Icc 0 1) u := by
    apply HasDerivAt.hasDerivWithinAt
    apply (hf _ (path hx hy hu)).diff.hasFDerivAt.comp_hasDerivAt
    simpa [γ] using (((hasDerivAt_id' u).pow 2).smul_const (y-x)).const_add x
  have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => gradient h₀ hy ha hu (hf _ (path hx hy hu)))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [dist_eq_norm_sub']
  simpa [γ] using hb

end Vacuum.Cap.Fringe
