module

public import Vacuum.Fixed.FrequencyInteractions
public import Vacuum.Fixed.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common weighted kernel for the two bilinear operators

The product and the conformal correction differ only by their
symbol. Transfer the Sobolev weights before summation, assigning
the output order to the larger input frequency.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Zonal

abbrev Symbol := ℕ → ℕ → ℕ → ℝ

structure Order (M : Symbol) (p q : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ i j l, Triangle i j l → |M i j l| ≤ C * freq i^p * freq j^q

def oneSymbol : Symbol := fun _ _ _ => 1

theorem order_one : Order oneSymbol 0 0 1 :=
  ⟨zero_le_one,by simp [oneSymbol]⟩

theorem order_grad : Order coupling 1 1 7 :=
  ⟨by norm_num,fun _ _ _ h => by simpa only [pow_one] using h.coupling_bound⟩

theorem order_correction : Order correction 2 3 85 :=
  ⟨by norm_num,fun _ _ _ h => h.correction_bound⟩

def kernel (M : Symbol) (p q k : ℕ) (i j l : ℕ) :=
  (freq l ^ k * (M i j l * gaunt i j l)) / (freq i^(k+p) * freq j^(k+q))

def decay (i : ℕ) := 1 / ((i:ℝ)+1)^3

def kernelScale (C : ℝ) (k : ℕ) := C * (2:ℝ)^(k+1)

structure Localized (K : Symbol) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  support : ∀ i j l, K i j l ≠ 0 → Triangle i j l
  decay_bound : ∀ i j l, |K i j l| ≤ A * decay (min i j)

variable {M : Symbol} {p q k : ℕ} {C : ℝ} {i j l : ℕ}

theorem decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity

theorem gaunt_min (i j l : ℕ) : |gaunt i j l| ≤ 2*freq (min i j) := by
  rcases le_total i j with h|h
  · rw [min_eq_left h]
    exact (gaunt_left _ _ _).trans (by linarith [one_add_le_freq i])
  rw [min_eq_right h]
  exact (gaunt_right _ _ _).trans (by linarith [one_add_le_freq j])

theorem Triangle.scale_max (h : Triangle i j l) : freq l ≤ 2*freq (max i j) := by
  rcases le_total i j with he|he
  · rw [max_eq_right he]
    exact h.flip.scaled he
  rw [max_eq_left he]
  exact h.scaled he

theorem frequency_product (i j : ℕ) :
    freq (min i j) * freq (max i j) = freq i * freq j := by
  rcases le_total i j with he|he
  · rw [min_eq_left he,max_eq_right he]
  rw [min_eq_right he,max_eq_left he,mul_comm]

theorem kernel_support (M : Symbol) (p q k i j l : ℕ) (h : kernel M p q k i j l ≠ 0) :
    Triangle i j l := by
  apply gaunt_triangle
  intro he
  simp [kernel,he] at h

theorem Order.raw (h : Order M p q C) (k : ℕ) (ht : Triangle i j l) :
    |kernel M p q k i j l| ≤ kernelScale C k * freq (min i j) / freq (min i j)^k := by
  have ha := freq_pos i
  have hb := freq_pos j
  have hu := freq_pos (min i j)
  have hc := h.nonneg
  rw [kernel,abs_div,abs_of_pos (by positivity : 0 < freq i^(k+p) * freq j^(k+q)),
    abs_mul,abs_mul,abs_of_pos (pow_pos (freq_pos l) _)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (freq_pos l).le ht.scale_max _)
    (mul_le_mul (h.bound _ _ _ ht) (gaunt_min _ _ _) (abs_nonneg _) (by positivity))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (pow_pos (mul_pos (by norm_num) (freq_pos _)) _).le) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity),kernelScale,pow_succ,mul_pow,
    pow_add,pow_add]
  have he : freq (min i j)^k * freq (max i j)^k = freq i^k * freq j^k := by
    rw [← mul_pow,frequency_product,mul_pow]
  apply le_of_eq
  linear_combination (2^k*(C*freq i^p*freq j^q)*(2*freq (min i j))) * he

theorem Order.localized (h : Order M p q C) (hk : 4 ≤ k) :
    Localized (kernel M p q k) (kernelScale C k) := by
  have hc := h.nonneg
  have hs : 0 ≤ kernelScale C k := by unfold kernelScale; positivity
  refine ⟨hs,kernel_support _ _ _ _,?_⟩
  intro i j l
  by_cases he : kernel M p q k i j l = 0
  · rw [he,abs_zero]
    exact mul_nonneg hs (decay_pos _).le
  apply (h.raw k (kernel_support _ _ _ _ _ _ _ he)).trans
  let a := min i j
  have ha := freq_pos a
  rw [decay,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs
  calc
    _ ≤ freq a * freq a^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_le_freq a) _) ha.le
    _ = freq a ^ 4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (one_le_freq _) hk

end Vacuum.Fixed.Zonal
