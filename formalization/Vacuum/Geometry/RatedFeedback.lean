module

public import Vacuum.Geometry.RatedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A tame inverse estimate from g = f + p g on a germ. Only the
low jet of p needs to be small. The high derivative appears
linearly and is never used as an absorption coefficient.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter
open scoped Topology

variable {Q : Type*} {n k : ℕ} {loc : Q → Vec} {K : Set Vec}
   {f g p : Q → Scalar} {a b : Q → ℝ}

def absorption (n : ℕ) (p : Scalar) (x : Vec) :=
  4 * (productConstant n + productConstant (Calc.low n)) * sumSq (Calc.low n) p x ≤ 1

theorem feedback_absorb {C S X F : ℝ} (h : X ≤ 2*F + 2*C*(S*X))
    (hx : 0 ≤ X) (hs : 4*C*S ≤ 1) : X ≤ 4*F := by
  linarith only [h,mul_le_mul_of_nonneg_right hs hx]

theorem absorption.small {p : Scalar} {x : Vec} (h : absorption n p x)
    (hk : k = n ∨ k = Calc.low n) : 4 * productConstant k * sumSq (Calc.low n) p x ≤ 1 := by
  have hp : productConstant k ≤ productConstant n + productConstant (Calc.low n) := by
    rcases hk with rfl|rfl
    · exact le_add_of_nonneg_right (productConstant_nonneg _)
    · exact le_add_of_nonneg_left (productConstant_nonneg _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4))
    (sumSq_nonneg ..)).trans h

theorem Levels.feedback (hf : Levels loc n f a b) (hp : Levels loc n p a b)
    (hg : ∀ q, ContDiffAt ℝ n (g q) (loc q))
    (he : ∀ q, g q =ᶠ[𝓝 (loc q)] fun y => f q y + p q y * g q y)
    (hs : ∀ q, absorption n (p q) (loc q)) (hb : ∀ q, b q ≤ 1) :
    Levels loc n g a b := by
  have hg' (q : Q) := (hg q).of_le (Nat.cast_le.mpr (low_le n))
  have hu : Rated loc (Calc.low n) g b := by
    obtain ⟨C,hC,hc⟩ := hf.low.bound
    refine ⟨hg',hf.low.nonneg,4*C,by positivity,?_⟩
    intro q
    have hh := (sumSq_congr (he q) (Calc.low n)).trans_le
      (sumSq_add (hf.low.regular q) ((hp.low.regular q).mul (hg' q)))
    have hm := sumSq_rough (hp.low.regular q) (hg' q)
    have hx := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))
    rw [← mul_assoc (2:ℝ)] at hx
    apply (feedback_absorb hx (sumSq_nonneg ..) ((hs q).small (.inr rfl))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc q) (by norm_num)
  refine ⟨⟨hg,hf.top.nonneg,?_⟩,hu⟩
  obtain ⟨A,hA,ha⟩ := hf.top.bound
  obtain ⟨B,hB,hr⟩ := hp.top.bound
  obtain ⟨C,hC,hc⟩ := hu.bound
  have ht := productConstant_nonneg n
  refine ⟨4*(A+productConstant n*(B*C)),by positivity,?_⟩
  intro q
  have hh := (sumSq_congr (he q) n).trans_le
    (sumSq_add (hf.top.regular q) ((hp.top.regular q).mul (hg q)))
  have hm := sumSq_tame (hp.top.regular q) (hg q)
  have hq := mul_le_mul (hr q) ((hc q).trans (mul_le_of_le_one_right hC (hb q)))
    (sumSq_nonneg ..) (mul_nonneg hB (hp.top.nonneg q))
  apply feedback_absorb (C:=productConstant n) (S:=sumSq (Calc.low n) (p q) (loc q))
    (F:=(A+productConstant n*(B*C))*a q) _ (sumSq_nonneg ..) ((hs q).small (.inl rfl)) |>.trans_eq
    (by ring)
  linarith only [hh,hm,ha q,mul_le_mul_of_nonneg_left hq ht]

end Vacuum.Geometry.Spin.Spherical.Calc
