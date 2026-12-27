module

public import Vacuum.Geometry.RayPrimitive
public import Vacuum.Geometry.ConormalWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Normalize by v exactly as in (7) and (9). Each conormal derivative
of the weighted output is controlled. The right-hand side places the
singular power outside the conormal derivatives, as in the curvature
norm.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.SignedRay

open MeasureTheory Set Filter
open scoped Topology

def weightedCost (r : SignedRay) (R σ : ℝ) (n : ℕ) (f : Scalar) :=
  ∫ t in Icc 0 R, mag σ (r.point t) * sumSq n f (r.point t)

variable {r : SignedRay} {R t σ : ℝ} {f : Scalar} {n : ℕ} {K : Set Vec}

theorem weighted_nonneg (r : SignedRay) (R σ : ℝ) (n : ℕ) (f : Scalar) :
    0 ≤ r.weightedCost R σ n f :=
  setIntegral_nonneg measurableSet_Icc fun _ _ =>
    mul_nonneg (mag_nonneg ..) (sumSq_nonneg ..)

theorem to_ratio (hv : 0 < r.v) (ht : 0 ≤ t) (σ : ℝ) :
    mag σ (r.point t) = t^σ / r.v^σ := by
  rw [mag,abs_div,r.point_size ht]
  change (t/|r.v|)^σ = _
  rw [abs_of_pos hv,Real.div_rpow ht hv.le]

theorem scale_cost (hv : 0 < r.v) (R σ : ℝ) (n : ℕ) (f : Scalar) :
    r.cost R σ n f = r.v^σ * r.weightedCost R σ n f := by
  have hp := Real.rpow_pos_of_pos hv σ
  unfold cost weightedCost
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [to_ratio hv ht.1,← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem scale_upper (hv : r.v ∈ Icc (1:ℝ) 2) (hs : σ ≤ 2) : r.v^σ ≤ 4 := by
  have ha := Real.rpow_le_rpow_of_exponent_le hv.1 hs
  rw [Real.rpow_two] at ha
  nlinarith [hv.1,hv.2]

theorem cost_le (hv : r.v ∈ Icc (1:ℝ) 2) (hs : σ ≤ 2) (R : ℝ) (n : ℕ) (f : Scalar) :
    r.cost R σ n f ≤ 4 * r.weightedCost R σ n f := by
  rw [scale_cost (zero_lt_one.trans_le hv.1)]
  exact mul_le_mul_of_nonneg_right (scale_upper hv hs) (weighted_nonneg ..)

theorem normalize (hv : r.v ∈ Icc (1:ℝ) 2) (ht : 0 ≤ t) (hs : -σ ≤ 2) :
    mag σ (r.point t) ≤ 4 * t^σ := by
  have hp := zero_lt_one.trans_le hv.1
  rw [to_ratio hp ht,div_eq_mul_inv,mul_comm,← Real.rpow_neg hp.le]
  exact mul_le_mul_of_nonneg_right (scale_upper hv hs) (Real.rpow_nonneg ht _)

theorem scaled_incoming (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {r : SignedRay} {R t : ℝ} {f : Scalar},
      r.smooth n R f → 0 < R → R ≤ 2 → t ∈ Icc 0 R → r.point t ∈ K →
      Annular (r.point t) →
      sumSq n (fun y => radial (1/6) y * f y) (r.point t) ≤
        A * (48 * (productConstant n * r.weightedCost R (4/3) n (normal f)) +
          (8/R) * r.cost R 0 n f) := by
  obtain ⟨B,hB,hb⟩ := weighted_product n (1/6) hc hk
  refine ⟨B*4,by positivity,?_⟩
  intro r R t f h hr hu ht hx ha
  have hv : r.v ∈ Icc (1:ℝ) 2 := ha.scale
  have hg := normalize (σ:=1/3) hv ht.1 (by norm_num)
  have hi := cost_le hv (by norm_num : (4/3:ℝ) ≤ 2) R n (normal f)
  have hh := h.incoming hr hu ht
  apply (hb _ _ hx ha ((h t ht).of_le (Nat.cast_le.mpr (Nat.le_succ _)))).trans
  rw [show (1/6:ℝ)+1/6 = 1/3 by norm_num,mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  linarith only [mul_le_mul_of_nonneg_right hg (sumSq_nonneg n f (r.point t)),
    hh,mul_le_mul_of_nonneg_left hi (productConstant_nonneg n)]

theorem scaled_outgoing (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {r : SignedRay} {R t : ℝ} {f : Scalar},
      r.smooth n R f → t ∈ Ioc 0 R → r.point t ∈ K → Annular (r.point t) →
      (∀ᶠ y in 𝓝 (r.point 0), y 0 = 0 → f y = 0) →
      sumSq n (fun y => radial (-(3/4)) y * f y) (r.point t) ≤
        A * r.weightedCost R (-(1/2)) n (normal f) := by
  obtain ⟨B,hB,hb⟩ := weighted_product n (-(3/4)) hc hk
  have hp := productConstant_nonneg n
  refine ⟨B*(32/3*productConstant n),by positivity,?_⟩
  intro r R t f h ht hx ha hz
  have hv : r.v ∈ Icc (1:ℝ) 2 := ha.scale
  have hg := normalize (σ:=-(3/2)) hv ht.1.le (by norm_num)
  have hi := cost_le hv (by norm_num : -(1/2:ℝ) ≤ 2) R n (normal f)
  have hh := h.outgoing ht hz
  apply (hb _ _ hx ha ((h t (Ioc_subset_Icc_self ht)).of_le
    (Nat.cast_le.mpr (Nat.le_succ _)))).trans
  rw [show -(3/4:ℝ)+ -(3/4) = -(3/2) by norm_num,mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  linarith only [mul_le_mul_of_nonneg_right hg (sumSq_nonneg n f (r.point t)),
    hh,mul_le_mul_of_nonneg_left hi hp]

end Vacuum.Geometry.Spin.Spherical.Calc.SignedRay
