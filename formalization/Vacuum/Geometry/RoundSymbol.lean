module

public import Vacuum.Geometry.RoundLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Expression of the two edth operators as smooth linear combinations
of the global rotations. For scalar raising the coefficients have
spin one. For spin-two lowering they are the conjugates. The
overlap law is derived from complex inversion.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

def symbol (z : Point) (i : Fin 3) : ℂ :=
  ![I*(1-complexCoord z ^ 2),-(1+complexCoord z ^ 2),-2*I*complexCoord z] i / (2*weight z)

def flip (i : Fin 3) : ℂ := if i=0 then 1 else -1

variable {z : Point}

theorem complex_radial (z : Point) :
    complexCoord z * conj (complexCoord z) = (radialSq z : ℂ) := by
  apply Complex.ext <;> simp [complexCoord_eq,mul_re,mul_im,radialSq,sq]
  ring

theorem invert_complex (h : z ∈ punctured) : complexCoord (invert z) = (complexCoord z)⁻¹ := by
  apply mul_right_cancel₀ (complexCoord_nonzero h)
  rw [inv_mul_cancel₀ (complexCoord_nonzero h)]
  have ht : complexCoord (invert z) = conj (complexCoord z) / (radialSq z : ℂ) := by
    simp only [complexCoord,invert,Matrix.cons_val_zero,Matrix.cons_val_one]
    push_cast
    simp only [map_add,map_mul,conj_I,conj_ofReal]
    ring
  rw [ht,div_mul_eq_mul_div,mul_comm,complex_radial]
  exact div_self (ofReal_ne_zero.mpr (show 0 < radialSq z from h).ne')

theorem symbol_invert (h : z ∈ punctured) (i : Fin 3) :
    symbol (invert z) i * flip i = unit z * symbol z i := by
  have hp := complexCoord_nonzero h
  have hc : conj (complexCoord z) ≠ 0 := by simpa using hp
  have hw := ofReal_ne_zero.mpr (weight_pos z).ne'
  fin_cases i <;> simp [symbol,flip,invert_complex h,weight_invert h,← complex_radial,unit] <;>
    field_simp <;> ring

theorem unit_norm (h : z ∈ punctured) : conj (unit z) * unit z = 1 := by
  rw [mul_comm,mul_conj,normSq_eq_norm_sq,norm_unit h,one_pow,ofReal_one]

theorem symbol_inv_conj (h : z ∈ punctured) (i : Fin 3) :
    conj (symbol (invert z) i) * flip i * unit z ^ 2 = unit z * conj (symbol z i) := by
  have he := congrArg (fun x => conj x) (symbol_invert h i)
  have hf : conj (flip i) = flip i := by
    unfold flip
    split <;> simp
  simp only [map_mul,hf] at he
  rw [he,sq,← mul_assoc,mul_right_comm (conj _),unit_norm h,one_mul,mul_comm]

theorem raise_symbol (f : Section) (z : Point) :
    raiseScalar f z = ∑ i, symbol z i * lie (basis i) 0 f z := by
  have hw := ofReal_ne_zero.mpr (weight_pos z).ne'
  simp [Fin.sum_univ_succ,symbol,basis,lie,X,Y,phase,complexCoord,raiseScalar]
  field_simp
  apply Complex.ext <;> simp [mul_re,mul_im,weight,sq,div_eq_mul_inv] <;> ring

theorem lower_symbol (m : ℝ) (f : Section) (z : Point) :
    lower m f z = ∑ i, conj (symbol z i) * lie (basis i) m f z := by
  have hw := ofReal_ne_zero.mpr (weight_pos z).ne'
  rw [← edth_lower]
  simp [Fin.sum_univ_succ,symbol,basis,lie,X,Y,phase,complexCoord,edth]
  field_simp
  apply Complex.ext <;> simp [mul_re,mul_im,weight,sq,div_eq_mul_inv] <;> ring

theorem lie_opposite (i : Fin 3) (m : ℝ) (f : Section) (z : Point) :
    lie (basis i) m f z = flip i * lie (opposite (basis i)) m f z := by
  fin_cases i <;> simp [basis,opposite,flip,lie,phase,X,Y] <;> ring

variable {f g : Section}

theorem overlap.raise (h : overlap 0 f g) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : overlap 1 (raiseScalar f) (raiseScalar g) := by
  intro z hz
  rw [raise_symbol,raise_symbol,pow_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_opposite i 0 g,← mul_assoc,symbol_invert hz]
  have he := h.lie (basis i) hf hg _ hz
  simp only [Nat.cast_zero,pow_zero,one_mul] at he
  rw [he,mul_assoc]

theorem overlap.lower (h : overlap 2 f g) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : overlap 1 (Round.lower 2 f) (Round.lower 2 g) := by
  intro z hz
  rw [lower_symbol,lower_symbol,pow_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_opposite i 2 g,← mul_assoc]
  have he := h.lie (basis i) hf hg _ hz
  norm_num at he
  rw [he,← mul_assoc,symbol_inv_conj hz,mul_assoc]

end Vacuum.Geometry.Spin.Spherical.Round
