module

public import Vacuum.Geometry.GaugeSobolev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise low-order calculus for UE-002. Applying a conormal
direction spends one available order, even for a velocity
coefficient with an affine denominator. The grade in all
products is that of the squared norm.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Set Filter
open scoped ComplexConjugate

variable {n k l : ℕ} {a : Amount n} {f : Signal n}

theorem sumSq_direction (n : ℕ) (i : Slot) (F : Scalar) (x : Vec) :
    sumSq n (du i F) x ≤ (bundle n).card * sumSq (n+1) F x := by
  unfold sumSq
  apply (Finset.sum_le_sum (s:=bundle n) (g:=fun _ => sumSq (n+1) F x) ?_).trans_eq
  · rw [Finset.sum_const,nsmul_eq_mul]; rfl
  intro I hI
  have h := (mem_bundle _ _).mp hI
  have ht := sumSq_ge (I:=I++[i]) (n:=n+1) (by simp; omega) F x
  rw [iter_append] at ht
  exact ht

theorem Control.direction (h : Control (k+1) f a) (i : Slot) :
    Control k (fun s => du i (f s)) a := by
  refine ⟨fun s => du_reg (h.regular s) i,h.nonneg,?_⟩
  intro K hc hk
  obtain ⟨C,hC,he⟩ := h.estimate hc hk
  refine ⟨(bundle k).card*C,by positivity,fun s hs => ?_⟩
  rw [mul_assoc]
  exact (sumSq_direction k i (f s) _).trans
    (mul_le_mul_of_nonneg_left (he _ hs) (by positivity))

theorem Control.less (h : Control k f a) (hl : l ≤ k) : Control l f a := by
  refine ⟨fun s => (h.regular s).of_le (Nat.cast_le.mpr hl),h.nonneg,?_⟩
  intro K hc hk
  obtain ⟨C,hC,he⟩ := h.estimate hc hk
  exact ⟨C,hC,fun s hs => (sumSq_mono hl _ _).trans (he s hs)⟩

def Site.shapeRate (s : Site n) := mag (-(1/3)) s.x * s.geom n
def Site.deviationRate (s : Site n) := s.shapeRate + s.geom n * s.shapeRate

theorem Site.shape_nonneg (s : Site n) : 0 ≤ s.shapeRate :=
  mul_nonneg (mag_nonneg ..) (s.geom_nonneg _)

theorem Site.to_shape (s : Site n) : s.geom n ≤ s.shapeRate :=
  le_mul_of_one_le_left (s.geom_nonneg _) ((mag_zero _).symm.le.trans
    (mag_anti s.annular (by norm_num)))

theorem Site.to_deviation (s : Site n) : s.shapeRate ≤ s.deviationRate :=
  le_add_of_nonneg_right (mul_nonneg (s.geom_nonneg _) s.shape_nonneg)

theorem Site.product_deviation (s : Site n) : s.geom n * s.shapeRate ≤ s.deviationRate :=
  le_add_of_nonneg_left s.shape_nonneg

theorem Site.weighted_deviation (s : Site n) (hh : s.geom n ≤ 1) :
    mag (1/3) s.x * s.deviationRate ≤ 2 * s.geom n := by
  have hu := mul_le_of_le_one_left s.shape_nonneg hh
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (mag_nonneg (1/3) s.x)).trans
  unfold Site.shapeRate
  rw [← two_mul,mul_left_comm,← mul_assoc (mag _ _),← mag_add s.annular,
    add_neg_cancel,mag_zero,one_mul]

theorem Control.shape (h : Control k f (fun s => s.geom n)) : Control k f Site.shapeRate :=
  h.mono Site.to_shape

theorem Control.deviation (h : Control k f Site.shapeRate) : Control k f Site.deviationRate :=
  h.mono Site.to_deviation

theorem Control.low_product {g : Signal n} (hf : Control k f (fun s => s.geom n))
    (hg : Control k g Site.shapeRate) :
    Control k (fun s x => f s x * g s x) Site.deviationRate :=
  (hf.multiply hg).mono Site.product_deviation

theorem CoeffBound.regular_part (h : CoeffBound f 0) : Control n f (fun s => s.geom n) := by
  simpa only [mag_zero,one_mul] using TwoLevels.high h

theorem CoeffBound.shape_part (h : CoeffBound f (-(1/3))) :
    Control n f Site.shapeRate := TwoLevels.high h

end Vacuum.Geometry.Spin.Spherical.Calc
