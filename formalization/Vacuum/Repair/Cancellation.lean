module

public import Vacuum.Repair.ShellBounds

/-!
# The Hölder cancellation estimate for the last three shell derivatives

All powers and comparison constants are uniform in a. Peeling off at
least one derivative from a nonempty word lets us subtract a constant
before taking an absolute value.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair

lemma transfer_power {t r p q : ℝ} (ht : 0 < t) (hr : 0 < r) (htr : t ≤ r)
    (hp : p ≤ q) (b : ℝ) :
    t^q * r^(-(b+q)) ≤ t^p * r^(-(b+p)) := by
  have h₁ : t^q = t^p * t^(q-p) := by
    rw [← Real.rpow_add ht]; ring_nf
  have h₂ : r^(q-p) * r^(-(b+q)) = r^(-(b+p)) := by
    rw [← Real.rpow_add hr]; ring_nf
  rw [h₁, mul_assoc, ← h₂]
  gcongr

namespace Newton

variable {a t r d K α p : ℝ} {m : ℕ} {f : Scalar} {x : Space}

lemma near_value (ht : 0 < t) (ha : 0 < a) (hd : 0 < d)
    (hf : Weighted m α (d+2) a K f) (h : 24*t ≤ radius a x) :
    |conv (shell t) f x| ≤ smallFactor [] * 2 ^ (d+2) * K *
      (t ^ (2:ℝ) * radius a x ^ (-(d+2))) := by
  have hk := hf.nonneg
  have hh : ∀ y : Space, |f y| ≤ K * radius a y ^ (-(d+2)) := by
    simpa using hf.bound [] (by simp)
  rw [conv_apply]
  have hsub (y : Space) (hy : ‖y‖ < 3*t) :
      |f (x-y)| ≤ K * (2 ^ (d+2) * radius a x ^ (-(d+2))) :=
    (hh (x-y)).trans <| mul_le_mul_of_nonneg_left
      (radius_pow ha (by rw [sub_sub_cancel]; linarith) (by linarith)) hk
  apply (shell_integral (g := fun y => f (x-y)) ht [] hsub).trans
  simp only [List.length_nil, Nat.cast_zero, sub_zero]
  exact le_of_eq (by ring)

lemma near_jet (ht : 0 < t) (hα : 0 < α)
    (hf : Weighted m α (d+2) a K f) (hc : HasCompactSupport f)
    (h : 24*t ≤ radius a x) (u v : Word) (hu : u ≠ []) (hv : v.length ≤ m) :
    |jet (u ++ v) (conv (shell t) f) x| ≤ smallFactor u * 3 ^ α * K *
      (t ^ (2 - (u.length:ℝ) + α) *
       radius a x ^ (-(d + ((u ++ v).length:ℝ) + (2 - (u.length:ℝ) + α)))) := by
  have hk := hf.nonneg
  have hr := show 0 < radius a x by linarith
  have hi := jet_smooth (shell_smooth t) u
  have hj := jet_compact (shell_compact ht) u
  rw [jet_conv_split (shell_smooth _) (shell_compact ht) hf.regular hc u v hv,
    conv_cancellation hi.continuous hj (jet_continuous hf.regular v hv)
      (jet_cancel (shell_smooth _) (shell_compact ht) u hu)]
  have hsub (y : Space) (hy : ‖y‖ < 3*t) :
      |jet v f (x-y) - jet v f x| ≤ K * (3*t)^α *
      radius a x ^ (-(d+2 + (v.length:ℝ) + α)) := by
    have hxy : ‖x-(x-y)‖ ≤ radius a x/8 := by rw [sub_sub_cancel]; linarith
    rw [abs_sub_comm]
    apply (hf.holder v hv _ _ hxy).trans
    rw [sub_sub_cancel]
    gcongr
  apply (shell_integral (g := fun y => jet v f (x-y) - jet v f x) ht u hsub).trans
  simp only [List.length_append, Nat.cast_add]
  rw [show d + ((u.length:ℝ) + v.length) + (2 - u.length + α) = d+2 + v.length + α by ring,
    Real.rpow_add ht (2-(u.length:ℝ)) α, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) ht.le]
  exact le_of_eq (by ring)

def peel (m : ℕ) (w : Word) := max 1 (w.length - m)

def innerFactor (m : ℕ) (d α : ℝ) (w : Word) : ℝ :=
  if w = [] then smallFactor [] * 2 ^ (d+2)
  else smallFactor (w.take (peel m w)) * 3 ^ α

lemma innerFactor_nonneg (m : ℕ) (d α : ℝ) (w : Word) : 0 ≤ innerFactor m d α w := by
  unfold innerFactor
  split <;> exact mul_nonneg (smallFactor_nonneg _) (by positivity)

lemma inner_shell (ht : 0 < t) (ha : 0 < a) (hd : 0 < d)
    (hα : 0 < α) (hα' : α < 1)
    (hf : Weighted m α (d+2) a K f) (hc : HasCompactSupport f)
    (h : 24*t ≤ radius a x) (w : Word) (hp : p ≤ α)
    (hwp : (w.length:ℝ)+p ≤ m+2+α) :
    |jet w (conv (shell t) f) x| ≤ innerFactor m d α w * K *
      (t ^ p * radius a x ^ (-(d + (w.length:ℝ) + p))) := by
  have hk := hf.nonneg
  have hr := radius_pos ha x
  have ht' : t ≤ radius a x := by linarith
  by_cases hw : w = []
  · subst w
    simp only [innerFactor, ↓reduceIte, jet_nil, List.length_nil, Nat.cast_zero, add_zero]
    exact (near_value ht ha hd hf h).trans <|
      mul_le_mul_of_nonneg_left (transfer_power ht hr ht' (by linarith) d)
        (mul_nonneg (mul_nonneg (smallFactor_nonneg _) (by positivity)) hk)
  let q := peel m w
  have hw' : 0 < w.length := List.length_pos_of_ne_nil hw
  have hq : q ≤ w.length := by unfold q peel; omega
  have hlt : (w.take q).length = q := by simp [min_eq_left hq]
  have hu : w.take q ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hlt]
    unfold q peel
    omega
  have hv : (w.drop q).length ≤ m := by rw [List.length_drop]; unfold q peel; omega
  have hp' : p ≤ 2 - (q:ℝ) + α := by
    by_cases he : w.length ≤ m+1
    · rw [show q = 1 by unfold q peel; omega]
      norm_num; linarith
    · rw [show q = w.length - m by unfold q peel; omega, Nat.cast_sub (by omega)]
      linarith
  have hs := near_jet ht hα hf hc h _ _ hu hv
  rw [List.take_append_drop, hlt] at hs
  apply hs.trans
  unfold innerFactor
  rw [ite_eq_right hw]
  exact mul_le_mul_of_nonneg_left (transfer_power ht hr ht' hp' _)
    (mul_nonneg (mul_nonneg (smallFactor_nonneg _) (by positivity)) hk)

end Newton
end Vacuum.Repair
