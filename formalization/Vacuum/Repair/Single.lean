module

public import Vacuum.Repair.Cancellation

/-!
# Uniform scale bounds for all shell derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

structure Input (m : ℕ) (α d a K : ℝ) (f : Scalar) : Prop where
  core : 0 < a
  weight : 0 < d
  weight_lt : d < 1
  exponent : 0 < α
  exponent_lt : α < 1
  data : Weighted m α (d+2) a K f
  compact : HasCompactSupport f

def power (d : ℝ) (w : Word) := d + (w.length:ℝ)

def factor (m : ℕ) (d α p : ℝ) (w : Word) :=
  innerFactor m d α w + largeFactor d w * 24 ^ (power d w + p)

variable {m : ℕ} {d α a K t p : ℝ} {f : Scalar}

lemma power_pos (hd : 0 < d) (w : Word) : 0 < power d w := by unfold power; positivity

lemma factor_nonneg (hd : d < 1) (m : ℕ) (α p : ℝ) (w : Word) :
    0 ≤ factor m d α p w :=
  add_nonneg (innerFactor_nonneg _ _ _ _) (mul_nonneg (largeFactor_nonneg hd _) (by positivity))

namespace Input

variable (h : Input m α d a K f)
include h

lemma continuous : Continuous f := h.data.regular.continuous

lemma uniform (ht : 0 < t) (w : Word) (x : Space) :
    |jet w (conv (shell t) f) x| ≤ largeFactor d w * K * t ^ (-power d w) :=
  whole_shell ht h.core h.weight h.weight_lt h.data w x

lemma localPower (ht : 0 < t) (w : Word) (x : Space) (hp : p ≤ α)
    (hwp : (w.length:ℝ)+p ≤ m+2+α) (hpos : 0 ≤ power d w + p) :
    |jet w (conv (shell t) f) x| ≤ factor m d α p w * K *
      (t ^ p * radius a x ^ (-(power d w + p))) := by
  have hk := h.data.nonneg
  have hr := radius_pos h.core x
  have hn := largeFactor_nonneg h.weight_lt w
  by_cases ht' : 24*t ≤ radius a x
  · apply (inner_shell ht h.core h.weight h.exponent h.exponent_lt h.data h.compact
      ht' w hp hwp).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hn (by positivity))) hk) (by positivity)
  have hq := rpow_down hr ht (by norm_num : 0 < (24:ℝ)) (le_of_not_ge ht') hpos
  calc
    _ ≤ _ := h.uniform ht w x
    _ = largeFactor d w * K * t ^ p * t ^ (-(power d w + p)) := by
      rw [mul_assoc (largeFactor d w * K) (t ^ p), ← Real.rpow_add ht,
        show p + -(power d w + p) = -power d w by ring]
    _ ≤ largeFactor d w * K * t ^ p *
        (24 ^ (power d w + p) * radius a x ^ (-(power d w + p))) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (largeFactor d w * 24 ^ (power d w + p)) * K *
        (t ^ p * radius a x ^ (-(power d w + p))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (innerFactor_nonneg _ _ _ _)) hk) (by positivity)

lemma smallPower (ht : 0 < t) (w : Word) (hw : w.length ≤ m+2) (x : Space) :
    |jet w (conv (shell t) f) x| ≤ factor m d α α w * K *
      (t ^ α * radius a x ^ (-(power d w + α))) := by
  refine h.localPower ht w x le_rfl ?_ (add_nonneg (power_pos h.weight w).le h.exponent.le)
  exact add_le_add_left (by exact_mod_cast hw) _

lemma gradientPower (ht : 0 < t) (w : Word) (hw : w.length ≤ m+2)
    (i : Index) (x : Space) :
    |diff i (jet w (conv (shell t) f)) x| ≤ factor m d α (α-1) (i::w) * K *
      (t ^ (α-1) * radius a x ^ (-(power d w + α))) := by
  have ha := h.exponent
  have hb := power_pos h.weight w
  have he : power d (i::w) + (α-1) = power d w + α := by simp [power]; ring
  rw [← he]
  refine h.localPower ht (i::w) x (by linarith) ?_ (by rw [he]; positivity)
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  have hh : (w.length:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hw
  linarith

end Input
end Vacuum.Repair.Newton
