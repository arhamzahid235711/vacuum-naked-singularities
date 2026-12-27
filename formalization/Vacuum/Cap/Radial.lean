module

public import Vacuum.Cap.Subsequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The front derivative bound of UE-004 gives a local modulus in the
common affine chart. The cubic segment from a point of the front
absorbs the singular derivative without differentiating the weight.
No uniform bound on the zeroth directional derivative at the front
itself is used.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

/-- The weighted normal derivative bound in the physical chart. -/
def Normal (f : Vec → ℝ) (A : ℝ) (z : Vec) : Prop :=
  z 0 ≠ 0 → |D (axis 0) f z| ≤ A * (1 + |z 0| ^ (-1/3 : ℝ))

/-- Bound at a fixed centre x. Away from the front all partials are
bounded on a sufficiently small ball. -/
structure Radial (f : Vec → ℝ) (x : Vec) (A : ℝ) (z : Vec) : Prop where
  diff : DifferentiableAt ℝ f z
  usual : ∀ i, i ≠ 0 ∨ x 0 ≠ 0 → |D (axis i) f z| ≤ A
  normal : x 0 = 0 → Normal f A z

private theorem cancel_cubic {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    t ^ 2 * d * (t ^ 3 * d) ^ (-1/3 : ℝ) = t * d ^ (2/3 : ℝ) := by
  have H : (t ^ 3) ^ (-1/3 : ℝ) = t⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le, show ((3 : ℕ) : ℝ) * (-1/3) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [Real.mul_rpow (by positivity) hd.le, H,
    show (2/3 : ℝ) = 1 + (-1/3) by norm_num, Real.rpow_add hd, Real.rpow_one]
  field_simp

private theorem scaled_bound {t d R A z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (hd : |d| ≤ R) (hA : 0 ≤ A)
    (hz : |z| ≤ A ∨ (t^3 * d ≠ 0 → |z| ≤ A * (1 + |t^3*d| ^ (-1/3 : ℝ)))) :
    |(3*t^2*d)*z| ≤ 3*A*(R + R^(2/3 : ℝ)) := by
  obtain ⟨ht,ht'⟩ := ht
  have ht2 : t^2 ≤ 1 := pow_le_one₀ ht ht'
  have he : t^2 * |d| ≤ R := (mul_le_of_le_one_left (abs_nonneg d) ht2).trans hd
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 3*t^2 by positivity)]
  by_cases h : t^3*d = 0
  · rcases mul_eq_zero.mp h with h|h
    · rw [pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp h]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
      positivity
    · rw [h, abs_zero, mul_zero, zero_mul]
      positivity
  have h' : |z| ≤ A * (1 + |t^3*d| ^ (-1/3 : ℝ)) := by
    rcases hz with h₁ | h₂
    · exact h₁.trans (le_mul_of_one_le_right hA (le_add_of_nonneg_right (by positivity)))
    · exact h₂ h
  have tp := ht.lt_of_ne (Ne.symm fun e => h (by simp [e]))
  have dp : 0 < |d| := abs_pos.mpr fun e => h (by simp [e])
  have hc : t ^ 2 * |d| * |t^3*d| ^ (-1/3 : ℝ) ≤ R ^ (2/3 : ℝ) := by
    rw [abs_mul, abs_pow, abs_of_pos tp, cancel_cubic tp dp]
    exact (mul_le_of_le_one_left (by positivity) ht').trans
      (Real.rpow_le_rpow dp.le hd (by norm_num))
  calc
    _ ≤ 3*t^2*|d| * (A * (1 + |t^3*d| ^ (-1/3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = 3*A*(t^2 * |d| + t^2 * |d| * |t^3*d| ^ (-1/3 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add he hc) (by positivity)

private theorem cubic_derivative {x y : Vec} {A t : ℝ} {f : Vec → ℝ}
    (hA : 0 ≤ A) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : Radial f x A (x + t^3 • (y-x))) :
    ‖fderiv ℝ f (x + t^3 • (y-x)) ((3*t^2) • (y-x))‖ ≤
      12*A*(‖y-x‖ + ‖y-x‖^(2/3 : ℝ)) := by
  set z := x + t^3 • (y-x)
  set v := (3*t^2) • (y-x)
  have hv (i : Fin 4) : |v i * D (axis i) f z| ≤ 3*A*(‖y-x‖ + ‖y-x‖^(2/3 : ℝ)) := by
    have hd : |(y-x) i| ≤ ‖y-x‖ := by simpa using norm_le_pi_norm (y-x) i
    refine scaled_bound ht (norm_nonneg (y-x)) hd hA ?_
    by_cases hi : i ≠ 0 ∨ x 0 ≠ 0
    · exact Or.inl (h.usual i hi)
    · push Not at hi
      obtain ⟨rfl,hx⟩ := hi
      have hz : z 0 = t^3 * (y-x) 0 := by simp [z, hx]
      right
      rw [← hz]
      exact h.normal hx
  have he : fderiv ℝ f z v = ∑ i, v i * D (axis i) f z := by
    conv_lhs => rw [← vec_expand v, map_sum]
    simp only [map_smul, smul_eq_mul, D]
  rw [Real.norm_eq_abs, he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hv i).trans ?_)
  simp
  linarith

/-- A neighbourhood estimate with the physical exponent 2/3. -/
theorem radial_modulus {x y : Vec} {A r : ℝ} {f : Vec → ℝ}
    (hA : 0 ≤ A) (hy : dist x y < r)
    (h : ∀ z ∈ Metric.ball x r, Radial f x A z) :
    dist (f x) (f y) ≤ 12*A*(dist x y + (dist x y)^(2/3 : ℝ)) := by
  let γ : ℝ → Vec := fun t => x + t^3 • (y-x)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Radial f x A (γ t) := by
    apply h
    rw [Metric.mem_ball]
    dsimp [γ]
    rw [dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg ht.1]
    rw [dist_eq_norm_sub'] at hy
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ ht.1 ht.2)) hy
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ t) ((3*t^2) • (y-x))) (Icc 0 1) t := by
    apply HasDerivAt.hasDerivWithinAt
    apply (hg t ht).diff.hasFDerivAt.comp_hasDerivAt
    simpa [γ] using (((hasDerivAt_id' t).pow 3).smul_const (y-x)).const_add x
  have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => cubic_derivative hA ht (hg t ht)) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [dist_eq_norm_sub', dist_eq_norm_sub']
  simpa [γ] using hb

/-- Eventual weighted estimates on a neighbourhood suffice. -/
theorem Oscillation.of_radial {f : ℕ → Vec → ℝ} {U : Set Vec}
    (hsize : ∀ x ∈ U, ∃ A, ∀ᶠ n in atTop, |f n x| ≤ A)
    (h : ∀ x ∈ U, ∃ A ≥ 0, ∃ r > 0, ∀ᶠ n in atTop,
       ∀ z ∈ Metric.ball x r, Radial (f n) x A z) : Oscillation f U := by
  refine ⟨hsize, fun x hx ε hε => ?_⟩
  obtain ⟨A,hA,r,hr,H⟩ := h x hx
  let m (d : ℝ) := 12*A*(d+d^(2/3 : ℝ))
  have hm : Continuous m := continuous_const.mul (continuous_id.add
    (Real.continuous_rpow_const (by norm_num)))
  have hm0 : m 0 = 0 := by simp [m, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousAt_iff.mp (hm.continuousAt (x := 0)) ε hε
  refine ⟨min r δ, lt_min hr hδ, H.mono fun n hn y _ hy => ?_⟩
  apply lt_of_le_of_lt (radial_modulus hA (lt_of_lt_of_le hy (min_le_left r δ)) hn)
  have hy' := Hδ (x := dist x y) (by simpa [abs_of_nonneg dist_nonneg] using (lt_of_lt_of_le hy (min_le_right r δ)))
  rw [hm0, Real.dist_eq, sub_zero] at hy'
  exact lt_of_le_of_lt (le_abs_self _) hy'

end Vacuum.Cap
