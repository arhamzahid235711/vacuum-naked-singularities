module

public import Vacuum.Repair.BackgroundBox

/-!
# Explicit triangular frame for the full positive spatial principal symbol
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

def upper (a b c d e f : ℝ) : Tensor := ![![a,b,c],![0,d,e],![0,0,f]]

def reverseUpper (a b c d e f : ℝ) : Tensor :=
  upper a⁻¹ (-b/(a*d)) ((b*e-c*d)/(a*d*f)) d⁻¹ (-e/(d*f)) f⁻¹

lemma upper_left {a d f : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (b c e : ℝ) (i j : Index) :
    ∑ k, reverseUpper a b c d e f i k * upper a b c d e f k j = eucl i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Index,reverseUpper,upper,eucl,Fin.sum_univ_three] <;>
    field_simp <;> ring

lemma upper_right {a d f : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (b c e : ℝ) (i j : Index) :
    ∑ k, upper a b c d e f i k * reverseUpper a b c d e f k j = eucl i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Index,reverseUpper,upper,eucl,Fin.sum_univ_three] <;>
    field_simp <;> ring

namespace Tri

variable (C : Tensor)

def a := Real.sqrt (C 0 0)
def b := C 0 1 / a C
def c := C 0 2 / a C
def second := C 1 1 - b C ^ 2
def d := Real.sqrt (second C)
def e := (C 1 2 - b C * c C) / d C
def third := C 2 2 - c C ^ 2 - e C ^ 2
def f := Real.sqrt (third C)

def frame := upper (a C) (b C) (c C) (d C) (e C) (f C)
def dual := reverseUpper (a C) (b C) (c C) (d C) (e C) (f C)

structure Good : Prop where
  symm : Symmetric C
  first : 0 < C 0 0
  pos₂ : 0 < second C
  pos₃ : 0 < third C

variable {C}

namespace Good

lemma a_pos (h : Good C) : 0 < a C := Real.sqrt_pos.mpr h.first
lemma d_pos (h : Good C) : 0 < d C := Real.sqrt_pos.mpr h.pos₂
lemma f_pos (h : Good C) : 0 < f C := Real.sqrt_pos.mpr h.pos₃

lemma left (h : Good C) (i j : Index) : ∑ k, dual C i k * frame C k j = eucl i j :=
  upper_left h.a_pos.ne' h.d_pos.ne' h.f_pos.ne' _ _ _ i j

lemma right (h : Good C) (i j : Index) : ∑ k, frame C i k * dual C k j = eucl i j :=
  upper_right h.a_pos.ne' h.d_pos.ne' h.f_pos.ne' _ _ _ i j

lemma square (h : Good C) (i j : Index) :
    ∑ k, frame C k i * frame C k j = C i j := by
  have h₀ : a C ^ 2 = C 0 0 := Real.sq_sqrt h.first.le
  have h₁ : a C * b C = C 0 1 := mul_div_cancel₀ _ h.a_pos.ne'
  have h₂ : a C * c C = C 0 2 := mul_div_cancel₀ _ h.a_pos.ne'
  have h₃ : d C ^ 2 = C 1 1 - b C ^ 2 := Real.sq_sqrt h.pos₂.le
  have h₄ : d C * e C = C 1 2 - b C * c C := mul_div_cancel₀ _ h.d_pos.ne'
  have h₅ : f C ^ 2 = C 2 2 - c C ^ 2 - e C ^ 2 := Real.sq_sqrt h.pos₃.le
  have h₆ := h.symm 0 1
  have h₇ := h.symm 0 2
  have h₈ := h.symm 1 2
  fin_cases i <;> fin_cases j <;> norm_num [Index,frame,upper,Fin.sum_univ_three] <;>
    linarith

end Good
end Tri
end LocalWave
end Vacuum.Repair
