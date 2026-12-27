module

public import Vacuum.Repair.WeightedRepair

/-!
# Ordinary Cartesian Hölder norms on open scaled regions
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

structure HolderOn (m : ℕ) (α K : ℝ) (s : Set Space) (f : Scalar) : Prop where
  nonneg : 0 ≤ K
  regular : ∀ x ∈ s, ContDiffAt ℝ m f x
  bound : ∀ w : Word, w.length ≤ m → ∀ x ∈ s, |jet w f x| ≤ K
  jump : ∀ w : Word, w.length ≤ m → ∀ x ∈ s, ∀ y ∈ s,
    |jet w f x-jet w f y| ≤ K * ‖x-y‖^α

namespace HolderOn

variable {m : ℕ} {K L α : ℝ} {s : Set Space} {f g : Scalar}

lemma mono (hf : HolderOn m α K s f) (hl : K ≤ L) : HolderOn m α L s f :=
  ⟨hf.nonneg.trans hl,hf.regular,fun w hw x hx => (hf.bound w hw x hx).trans hl,
    fun w hw x hx y hy => (hf.jump w hw x hx y hy).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))⟩

lemma congr (hf : HolderOn m α K s f) (h : ∀ x ∈ s, g =ᶠ[𝓝 x] f) : HolderOn m α K s g := by
  refine ⟨hf.nonneg,fun x hx => (hf.regular x hx).congr_of_eventuallyEq (h x hx),?_,?_⟩
  · intro w hw x hx
    rw [(jet_local (h x hx) w).eq_of_nhds]
    exact hf.bound w hw x hx
  intro w hw x hx y hy
  rw [(jet_local (h x hx) w).eq_of_nhds, (jet_local (h y hy) w).eq_of_nhds]
  exact hf.jump w hw x hx y hy

lemma near (hα : 0 < α) (hα' : α < 1) (hk : 0 ≤ K) (hr : ∀ x ∈ s, ContDiffAt ℝ m f x)
    (hb : ∀ w : Word, w.length ≤ m → ∀ x ∈ s, |jet w f x| ≤ K)
    (hh : ∀ w : Word, w.length ≤ m → ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ 1/16 →
      |jet w f x-jet w f y| ≤ K * ‖x-y‖^α) : HolderOn m α (32*K) s f := by
  refine ⟨by positivity,hr,fun w hw x hx => (hb w hw x hx).trans (by linarith),?_⟩
  intro w hw x hx y hy
  by_cases he : ‖x-y‖ ≤ 1/16
  · exact (hh w hw x hx y hy he).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have ht : 1/16 ≤ ‖x-y‖^α := by
    have ht' := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/16)
      (by norm_num) hα'.le
    rw [Real.rpow_one] at ht'
    exact ht'.trans (Real.rpow_le_rpow (by norm_num) (le_of_not_ge he) hα.le)
  apply (abs_sub _ _).trans
  exact (add_le_add (hb w hw x hx) (hb w hw y hy)).trans
    (le_trans (le_of_eq (by ring : K+K = 32*K*(1/16)))
      (mul_le_mul_of_nonneg_left ht (by positivity)))

end HolderOn

def scaleCost (m : ℕ) (d b : ℝ) : ℝ := 2 ^ (d+b+(m:ℝ)+1)

variable {m : ℕ} {a b d r K α j : ℝ} {x : Space} {f : Scalar}

lemma scalar_factor (ha : 0 < a) (hr : 0 < r) (h : r ≤ 2 * radius a x)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hj : 0 ≤ j) (hj' : j ≤ m+1) :
    r^(b+j) * radius a x ^ (-(d+b+j)) ≤ scaleCost m d b * r^(-d) := by
  have he := compare_rpow (radius_pos ha x) hr (by norm_num : (1:ℝ) ≤ 2) h
    (by positivity : 0 ≤ d+b+j) (by linarith : d+b+j ≤ d+b+(m:ℝ)+1)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r^(b+j))).trans
  rw [mul_left_comm, ← Real.rpow_add hr,show b+j + -(d+b+j) = -d by ring]
  exact le_rfl

lemma rescale_bound (h : Weighted m α (d+b) a K f)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (w : Word) (hw : w.length ≤ m) (x : Space) (hx : r ≤ 2 * radius a (r • x)) :
    |jet w (rescale r b f) x| ≤ scaleCost m d b * K * r^(-d) := by
  have hle : (w.length:ℝ) ≤ m := by exact_mod_cast hw
  have hh := scalar_factor ha hr hx hd hb (by positivity : 0 ≤ (w.length:ℝ))
    (by linarith : (w.length:ℝ) ≤ m+1)
  rw [rescale,jet_dilate h.regular _ _ _ hw,dilate,abs_mul,abs_of_pos (by positivity :
    0 < r^b*r^w.length),← Real.rpow_natCast,← Real.rpow_add hr]
  apply (mul_le_mul_of_nonneg_left (h.bound w hw _) (by positivity :
    0 ≤ r^(b+(w.length:ℝ)))).trans
  rw [mul_left_comm, mul_comm (scaleCost m d b),mul_assoc K]
  exact mul_le_mul_of_nonneg_left hh h.nonneg

end Vacuum.Repair
