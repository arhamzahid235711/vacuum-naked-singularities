module

public import Vacuum.Repair.WeightShift
public import Vacuum.Repair.Diagonal

/-!
# Simultaneous norms for the correction and metric pair
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

namespace Potential

variable {m n : ℕ} {a α d K L : ℝ} {U V : Potential}

lemma Bound.nonneg (h : Bound m α d a K U) : 0 ≤ K := h.1.nonneg

lemma Bound.h (h : Bound m α d a K U) : Weighted m α d a K (scalar U) := h.1

lemma Bound.X (h : Bound m α d a K U) (i : Index) :
    Weighted m α d a K (vector U i) := h.2 i

lemma Bound.mono (ha : 0 < a) (h : Bound m α d a K U) (hk : K ≤ L) : Bound m α d a L U :=
  ⟨h.1.mono ha hk,fun i => (h.2 i).mono ha hk⟩

lemma Bound.lower (h : Bound m α d a K U) (hn : n ≤ m) : Bound n α d a K U :=
  ⟨h.1.lower hn,fun i => (h.2 i).lower hn⟩

lemma Bound.zero (m : ℕ) (α d a : ℝ) : Bound m α d a 0 0 :=
  ⟨Weighted.zero m α d a,fun _ => Weighted.zero m α d a⟩

lemma Bound.add (h : Bound m α d a K U) (h' : Bound m α d a L V) :
    Bound m α d a (K+L) (U+V) :=
  ⟨h.1.add h'.1,fun i => (h.2 i).add (h'.2 i)⟩

lemma Bound.neg (h : Bound m α d a K U) : Bound m α d a K (-U) :=
  ⟨h.1.neg,fun i => (h.2 i).neg⟩

lemma Bound.sub (h : Bound m α d a K U) (h' : Bound m α d a L V) :
    Bound m α d a (K+L) (U-V) :=
  ⟨h.1.sub h'.1,fun i => (h.2 i).sub (h'.2 i)⟩

def product (χ : Scalar) (U : Potential) : Potential := fun x => χ x • U x

lemma product_sub (χ : Scalar) (U V : Potential) :
    product χ U - product χ V = product χ (U-V) := by
  funext x
  simp [product, smul_sub]

lemma Bound.product (ha : 0 < a) {χ : Scalar} (hc : Weighted m α 0 a L χ)
    (h : Bound m α d a K U) :
    Bound m α d a (productCost m 0 * L * K) (product χ U) := by
  have hs {f : Scalar} (hf : Weighted m α d a K f) :
      Weighted m α d a (productCost m 0 * L * K) (χ*f) := by
    have hh := hc.mul ha le_rfl hf
    rwa [zero_add] at hh
  exact ⟨hs h.1,fun i => hs (h.2 i)⟩

lemma product_compact {χ : Scalar} (h : HasCompactSupport χ) (U : Potential) :
    Compact (product χ U) :=
  ⟨h.mul_right (f' := scalar U), fun i => h.mul_right (f' := vector U i)⟩

lemma Compact.neg (h : Compact U) : Compact (-U) := ⟨h.1.neg,fun i => (h.2 i).neg⟩

lemma Compact.sub (h : Compact U) (h' : Compact V) : Compact (U-V) :=
  ⟨h.1.sub h'.1,fun i => (h.2 i).sub (h'.2 i)⟩

lemma Bound.div (h : Bound (m+1) α d a K U) :
    Weighted m α (d+1) a (3*K) (divergence U) := by
  have hh := Weighted.sum Finset.univ (fun i => diff i (vector U i))
    (fun _ => K) (fun i _ => (h.X i).derivative i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index, Fintype.card_fin,
    Nat.cast_ofNat] at hh
  exact hh

lemma Bound.str (h : Bound (m+1) α d a K U) (i j : Index) :
    Weighted m α (d+1) a (K+K) (strain U i j) :=
  ((h.X j).derivative i).add ((h.X i).derivative j)

end Potential

namespace Data

structure Bound (m : ℕ) (α d a K : ℝ) (D : Data) : Prop where
  g : ∀ i j, Weighted (m+2) α d a K (D.met i j)
  K : ∀ i j, Weighted (m+1) α (d+1) a K (D.curv i j)

variable {m : ℕ} {a α d K L : ℝ} {D E : Data}

lemma Bound.nonneg (h : Bound m α d a K D) : 0 ≤ K := (h.g 0 0).nonneg

lemma Bound.regular (h : Bound m α d a K D) : Regular m D :=
  ⟨fun i j => (h.g i j).regular, fun i j => (h.K i j).regular⟩

lemma Bound.mono (ha : 0 < a) (h : Bound m α d a K D) (hk : K ≤ L) : Bound m α d a L D :=
  ⟨fun i j => (h.g i j).mono ha hk, fun i j => (h.K i j).mono ha hk⟩

lemma Bound.add (h : Bound m α d a K D) (h' : Bound m α d a L E) :
    Bound m α d a (K+L) (D+E) :=
  ⟨fun i j => (h.g i j).add (h'.g i j),fun i j => (h.K i j).add (h'.K i j)⟩

lemma Bound.sub (h : Bound m α d a K D) (h' : Bound m α d a L E) :
    Bound m α d a (K+L) (D-E) :=
  ⟨fun i j => (h.g i j).sub (h'.g i j),fun i j => (h.K i j).sub (h'.K i j)⟩

lemma Bound.core_weaken (ha : 0 < a) (hd : 0 ≤ d) (h : Bound m α d a (K*a^d) D) :
    Bound m α 0 a K D := by
  constructor
  · intro i j
    apply Weighted.core_weaken ha hd
    rw [add_zero]
    exact h.g i j
  intro i j
  rw [zero_add]
  exact (h.K i j).core_weaken ha hd

end Data

namespace Potential

lemma Bound.correction {m : ℕ} {a α d K : ℝ} {U : Potential}
    (ha : 0 < a) (h : Bound (m+2) α d a K U) :
    Data.Bound m α d a (4*K) (york U) := by
  have hk := h.nonneg
  constructor
  · intro i j
    rw [york_met]
    apply (h.h.smul _).mono ha
    by_cases he : i = j <;> simp [eucl, he] <;> linarith
  intro i j
  rw [york_curv]
  apply ((h.str i j).sub (h.div.smul _)).mono ha
  by_cases he : i = j <;> simp [eucl, he] <;> linarith

end Potential
end Vacuum.Repair
