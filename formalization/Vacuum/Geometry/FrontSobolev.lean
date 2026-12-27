module

public import Vacuum.Geometry.FrontDyad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product estimates for the actual three-dimensional front measure.
The top derivatives are integrated before any supremum in the affine
clock. The Lipschitz factors consume only three spare derivatives. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology ComplexConjugate

def amount (n : ℕ) (F : Scalar) := cutMass 0 (sumSq n F)

variable {n k : ℕ} {F G : Scalar} {v : ℝ} {z : Point}

theorem amount_nonneg (n : ℕ) (F : Scalar) : 0 ≤ amount n F :=
  setIntegral_nonneg labels_compact.measurableSet fun _ _ => sumSq_nonneg ..

theorem amount_congr (hf : FrontSmooth n F) (hg : FrontSmooth n G)
    (he : ∀ v ∈ doubled, ∀ z ∈ disk, ∀ᶠ y in 𝓝 (place 0 v z), y 0 = 0 → F y = G y) :
    amount n F = amount n G := by
  apply setIntegral_congr_fun labels_compact.measurableSet
  intro w hw
  simp only [atRatio_front]
  exact sumSq_front rfl (hf _ hw.1 _ hw.2) (hg _ hw.1 _ hw.2) (he _ hw.1 _ hw.2)

theorem front_sobolev (hf : FrontSmooth n F) (hk : k+3 ≤ n)
    (hv : v ∈ doubled) (hz : z ∈ disk) :
    sumSq k F (place 0 v z) ≤ slabCost k * amount n F := by
  unfold amount
  rw [hf.finite.mass]
  have ht : ∀ t ∈ doubled, ∀ y ∈ disk, ContDiffAt ℝ n F (travel 0 y t) :=
    by simpa only [travel,zero_mul,FrontSmooth] using hf
  simpa only [travel,zero_mul] using
    ratio_sobolev ht hk hv hz hf.finite.rows (Eventually.of_forall fun t => by simp)

theorem bracket_continuous (hf : FrontSmooth n F) (hg : FrontSmooth n G) :
    FrontContinuous (bracketRate n (F,G)) := by
  intro t ht y hy
  have hh := hf _ ht _ hy
  have hj := hg _ ht _ hy
  exact ((sumSq_cont hh).mul (sumSq_cont (hj.of_le (Nat.cast_le.mpr (low_le _))))).add
    ((sumSq_cont (hh.of_le (Nat.cast_le.mpr (low_le _)))).mul (sumSq_cont hj))

theorem bracket_mass (hn : 6 ≤ n) (hf : FrontSmooth n F) (hg : FrontSmooth n G) :
    cutMass 0 (bracketRate n (F,G)) ≤
      (2*slabCost (low n)) * (amount n F * amount n G) := by
  have hk : low n + 3 ≤ n := by unfold low; omega
  apply ((bracket_continuous hf hg).compare
    ((hf.finite.scale (slabCost (low n)*amount n G)).add
    (hg.finite.scale (slabCost (low n)*amount n F))) ?_).trans_eq
  · rw [add_cut (hf.finite.scale _) (hg.finite.scale _),scale_cut,scale_cut]
    unfold amount
    ring
  intro v hv z hz
  unfold bracketRate
  rw [mul_comm (sumSq n _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (front_sobolev hg hk hv hz) (sumSq_nonneg ..))
    (mul_le_mul_of_nonneg_right (front_sobolev hf hk hv hz) (sumSq_nonneg ..))

theorem amount_product (hn : 6 ≤ n) (hf : FrontSmooth n F) (hg : FrontSmooth n G) :
    amount n (fun x => F x * G x) ≤
      (productConstant n * (2*slabCost (low n))) * (amount n F * amount n G) := by
  have hh : FrontSmooth n (fun x => F x * G x) :=
    fun _ ht _ hy => (hf _ ht _ hy).mul (hg _ ht _ hy)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bracket_mass hn hf hg)
    (productConstant_nonneg n))
  rw [← scale_cut]
  exact hh.finite.compare ((bracket_continuous hf hg).scale _) fun _ hv _ hz => by
    unfold bracketRate
    rw [add_comm]
    exact sumSq_tame (hf _ hv _ hz) (hg _ hv _ hz)

theorem amount_add (hf : FrontSmooth n F) (hg : FrontSmooth n G) :
    amount n (fun x => F x + G x) ≤ 2 * amount n F + 2 * amount n G := by
  have hh : FrontSmooth n (fun x => F x + G x) :=
    fun _ ht _ hy => (hf _ ht _ hy).add (hg _ ht _ hy)
  apply (hh.finite.compare ((hf.finite.scale 2).add (hg.finite.scale 2))
    (fun _ hv _ hz => sumSq_add (hf _ hv _ hz) (hg _ hv _ hz))).trans_eq
  rw [add_cut (hf.finite.scale _) (hg.finite.scale _),scale_cut,scale_cut]
  rfl

theorem amount_scale (c : ℂ) (hf : FrontSmooth n F) :
    amount n (fun x => c*F x) = normSq c * amount n F := by
  unfold amount
  rw [← scale_cut]
  apply setIntegral_congr_fun labels_compact.measurableSet
  intro w hw
  simp only [atRatio_front]
  exact sumSq_const _ (hf _ hw.1 _ hw.2)

theorem amount_conj (hf : FrontSmooth n F) :
    amount n (fun x => conj (F x)) = amount n F := by
  apply setIntegral_congr_fun labels_compact.measurableSet
  intro w hw
  simp only [atRatio_front]
  exact sumSq_cnj (hf _ hw.1 _ hw.2)

end Vacuum.Geometry.Spin.Spherical.Round.Front
