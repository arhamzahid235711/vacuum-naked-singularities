module

public import Vacuum.Repair.Inverse

/-!
# Weighted Hölder estimate by splitting at the interpoint distance

The small shells use pointwise cancellation. On the large shells we
integrate one further Cartesian derivative on a convex ball. The two
summable ratios require precisely 0 < α < 1.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

def jumpFactor (m : ℕ) (d α : ℝ) (w : Word) :=
  factor m d α α w * (1 + 2 ^ (power d w + α))

def riseFactor (m : ℕ) (d α : ℝ) (w : Word) :=
  (∑ i, factor m d α (α-1) (i::w)) * 2 ^ (power d w + α)

def holderFactor (m : ℕ) (d α : ℝ) (w : Word) :=
  riseFactor m d α w * outerSum (α-1) + jumpFactor m d α w * innerSum α

variable {m : ℕ} {d α a K t s : ℝ} {f : Scalar} {x y : Space}

namespace Input

variable (h : Input m α d a K f)
include h

lemma jump (ht : 0 < t) (w : Word) (hw : w.length ≤ m+2)
    (hxy : ‖x-y‖ ≤ radius a x / 2) :
    |jet w (conv (shell t) f) x - jet w (conv (shell t) f) y| ≤
      jumpFactor m d α w * K * radius a x ^ (-(power d w + α)) * t ^ α := by
  have ha := h.exponent
  have hb := power_pos h.weight w
  have hk := h.data.nonneg
  have hF := factor_nonneg h.weight_lt m α α w
  have hr := radius_pow h.core hxy (show 0 ≤ power d w + α by positivity)
  apply (abs_sub _ _).trans
  apply (add_le_add (h.smallPower ht w hw x) (h.smallPower ht w hw y)).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg ht.le α)) (mul_nonneg hF hk))).trans
  unfold jumpFactor
  exact le_of_eq (by ring)

lemma rise (ht : 0 < t) (w : Word) (hw : w.length ≤ m+2)
    (hxy : ‖x-y‖ ≤ radius a x / 2) :
    |jet w (conv (shell t) f) x - jet w (conv (shell t) f) y| ≤
      riseFactor m d α w * K * radius a x ^ (-(power d w + α)) * ‖x-y‖ * t ^ (α-1) := by
  have ha := h.exponent
  have hb := power_pos h.weight w
  have hk := h.data.nonneg
  have hr := radius_pos h.core x
  let M := fun i => factor m d α (α-1) (i::w) *
    (K * (t^(α-1) * (2^(power d w + α) * radius a x ^ (-(power d w + α)))))
  have hM (i : Index) (z : Space) (hz : ‖x-z‖ ≤ radius a x/2) :
      |diff i (jet w (conv (shell t) f)) z| ≤ M i := by
    have hh := radius_pow h.core hz (show 0 ≤ power d w + α by positivity)
    apply (h.gradientPower ht w hw i z).trans
    unfold M
    rw [← mul_assoc (factor m d α (α-1) (i::w)) K]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht.le _))
      (mul_nonneg (factor_nonneg h.weight_lt _ _ _ _) hk)
  apply (finite_difference (by positivity) hxy
    ((jet_smooth (single_smooth ht h.continuous) w).differentiable (by simp)) M hM).trans
  unfold M riseFactor
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)

lemma piece_difference (hs : 0 < s) (w : Word) (hw : w.length ≤ m+2)
    (hxy : ‖x-y‖ ≤ radius a x / 2) (n : ℕ) :
    |jet w (piece s f n) x - jet w (piece s f n) y| ≤
      riseFactor m d α w * K * radius a x ^ (-(power d w + α)) * ‖x-y‖ *
        large s n ^ (α-1) +
      jumpFactor m d α w * K * radius a x ^ (-(power d w + α)) * small s (n+1) ^ α := by
  rw [piece_jet hs h.continuous, piece_jet hs h.continuous, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add
    (h.rise (large_pos hs _) w hw hxy) (h.jump (small_pos hs _) w hw hxy))

theorem holder (w : Word) (hw : w.length ≤ m+2) (hxy : ‖x-y‖ ≤ radius a x / 2) :
    |jet w (potential f) x - jet w (potential f) y| ≤
      holderFactor m d α w * K * ‖x-y‖^α * radius a x ^ (-(power d w + α)) := by
  by_cases he : x = y
  · simp [he, Real.zero_rpow h.exponent.ne']
  have hs := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hh := (h.hasSum hs w hw x).sub (h.hasSum hs w hw y)
  apply (both_bound hh hs (sub_neg.mpr h.exponent_lt) h.exponent _ _
    (h.piece_difference hs w hw hxy)).trans
  have hpow : ‖x-y‖ * ‖x-y‖ ^ (α-1) = ‖x-y‖^α := by
    rw [Real.rpow_sub hs, Real.rpow_one]
    field_simp
  unfold holderFactor
  apply le_of_eq
  linear_combination riseFactor m d α w * K * radius a x ^ (-(power d w + α)) *
    outerSum (α-1) * hpow

end Input
end Vacuum.Repair.Newton
