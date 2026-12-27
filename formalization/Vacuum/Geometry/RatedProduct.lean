module

public import Vacuum.Geometry.Rated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two-level rules express the gain of one additional power
of the low size, including arbitrary products of the tilted
coefficients. All constants remain independent of the sample.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter
open scoped Topology

variable {Q : Type*} {n : ℕ} {loc : Q → Vec} {K : Set Vec}
   {f g : Q → Scalar} {a b c d : Q → ℝ}

structure Levels (loc : Q → Vec) (n : ℕ) (f : Q → Scalar) (a b : Q → ℝ) : Prop where
  top : Rated loc n f a
  low : Rated loc (Calc.low n) f b

namespace Levels

theorem mono (h : Levels loc n f a b) (he : ∀ q, a q ≤ c q) (he' : ∀ q, b q ≤ d q) :
    Levels loc n f c d := ⟨h.top.mono he,h.low.mono he'⟩

theorem congr (h : Levels loc n f a b) (he : ∀ q, f q =ᶠ[𝓝 (loc q)] g q) :
    Levels loc n g a b := ⟨h.top.congr he,h.low.congr he⟩

theorem eq (h : Levels loc n f a b) (he : ∀ q x, f q x = g q x) :
    Levels loc n g a b := ⟨h.top.eq he,h.low.eq he⟩

theorem add (h : Levels loc n f a b) (h' : Levels loc n g a b) :
    Levels loc n (fun q x => f q x + g q x) a b := ⟨h.top.add h'.top,h.low.add h'.low⟩

theorem sub (h : Levels loc n f a b) (h' : Levels loc n g a b) :
    Levels loc n (fun q x => f q x - g q x) a b := ⟨h.top.sub h'.top,h.low.sub h'.low⟩

theorem scale (h : Levels loc n f a b) (z : ℂ) :
    Levels loc n (fun q x => z * f q x) a b := ⟨h.top.scale z,h.low.scale z⟩

theorem smooth (h : Levels loc n f a b) {p : Scalar} (hp : coeff p)
    (hc : IsCompact K) (hk : K ⊆ patch) (he : ∀ q, loc q ∈ K) :
    Levels loc n (fun q x => p x * f q x) a b :=
  ⟨h.top.smooth hp hc hk he,h.low.smooth hp hc hk he⟩

theorem product (h : Levels loc n f a b) (h' : Levels loc n g c d) :
    Levels loc n (fun q x => f q x * g q x) (fun q => b q * c q + a q * d q)
      (fun q => b q * d q) := by
  obtain ⟨A,hA,ha⟩ := h.top.bound
  obtain ⟨B,hB,hb⟩ := h.low.bound
  obtain ⟨C,hC,hc⟩ := h'.top.bound
  obtain ⟨D,hD,hd⟩ := h'.low.bound
  have hl (q : Q) := mul_nonneg (h.low.nonneg q) (h'.top.nonneg q)
  have hr (q : Q) := mul_nonneg (h.top.nonneg q) (h'.low.nonneg q)
  refine ⟨⟨fun q => (h.top.regular q).mul (h'.top.regular q),
    fun q => add_nonneg (hl q) (hr q),productConstant n * max (B*C) (A*D),
    mul_nonneg (productConstant_nonneg _) (by positivity),?_⟩,h.low.mul h'.low⟩
  intro q
  have hl' := mul_le_mul (hb q) (hc q) (sumSq_nonneg ..) (mul_nonneg hB (h.low.nonneg q))
  have hr' := mul_le_mul (ha q) (hd q) (sumSq_nonneg ..) (mul_nonneg hA (h.top.nonneg q))
  rw [mul_mul_mul_comm B] at hl'
  rw [mul_mul_mul_comm A] at hr'
  apply (sumSq_tame (h.top.regular q) (h'.top.regular q)).trans
  rw [mul_assoc,mul_add (max _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hl'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl q)))
    (hr'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hr q))))
    (productConstant_nonneg _)

theorem nonlinear (h : Levels loc n f a b) (h' : Levels loc n g a b) :
    Levels loc n (fun q x => f q x * g q x) (fun q => a q * b q)
      (fun q => b q * b q) := by
  have hp := h.product h'
  exact ⟨hp.top.factor_le (by norm_num : (0:ℝ) ≤ 2)
    (fun q => mul_nonneg (h.top.nonneg _) (h.low.nonneg _))
    (fun _ => le_of_eq (by ring)),hp.low⟩

theorem combine (h : Levels loc n f a b) (h' : Levels loc n g a b) (hb : ∀ q, b q ≤ 1) :
    Levels loc n (fun q x => f q x * g q x) a b :=
  (h.nonlinear h').mono (fun q => mul_le_of_le_one_right (h.top.nonneg _) (hb q))
    (fun q => mul_le_of_le_one_right (h.low.nonneg _) (hb q))

end Levels
end Vacuum.Geometry.Spin.Spherical.Calc
