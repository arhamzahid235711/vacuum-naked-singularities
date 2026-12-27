module

public import Vacuum.Fixed.InverseHeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coefficients for the inverse Laplace formula

The reciprocal principal coefficient has the same two-order
regularity. The flux relation below is polynomial at the equator.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

def reciprocal (d e c : ℝ → ℝ) (t : ℝ) := e t*c t*(d t)⁻¹*(d t)⁻¹

variable {m k : ℕ} {a : Axis k} {r : Relabel} {d e c : ℝ → ℝ} {p w : Fields k}

namespace Factors
variable (h : Factors m a d e c)
include h

theorem reciprocal_mem (hm : 4 ≤ m) : InOrder m (reciprocal d e c) :=
  ((h.equator.mem.mul h.pole.mem hm).mul h.slope.inv hm).mul h.slope.inv hm

theorem reciprocal_bound (t) (ht : t ∈ heights) : reciprocal d e c t ≤ 9 := by
  obtain ⟨he,he'⟩ := h.equator.bounds _ ht
  obtain ⟨hc,hc'⟩ := h.pole.bounds _ ht
  have hd := (h.slope.bounds _ ht).1
  have hd' : 0 < d t := by linarith
  unfold reciprocal
  field_simp
  nlinarith [mul_le_mul he' hc' (by linarith) (by norm_num)]

theorem product (t) (ht : t ∈ heights) :
    principal d e c t * reciprocal d e c t = 1 := by
  have hd : 0 < d t := lt_of_lt_of_le (by norm_num) (h.slope.bounds _ ht).1
  have he : 0 < e t := lt_of_lt_of_le (by norm_num) (h.equator.bounds _ ht).1
  have hc : 0 < c t := lt_of_lt_of_le (by norm_num) (h.pole.bounds _ ht).1
  unfold principal reciprocal
  field_simp

end Factors

namespace Reverse
variable (h : Reverse m a r d e c p w)
include h

theorem p_eq (t) (ht : t ∈ strip) : p a t = 2*a.F t*deriv a.F t := by
  have hp := ((h.direct.flux a).first t ht).unique ((a.regular t ht).hasDerivAt.fun_pow 2)
  norm_num at hp
  exact hp

theorem p_reg (t) (ht : t ∈ strip) : p a t = 2*t*d t := by
  rw [h.p_eq _ ht,mul_assoc,h.factors.derivative t ht,mul_assoc]

theorem cross (t) (ht : t ∈ strip) :
    R t*p a t*deriv a.F t = 2*a.F t*R (a.F t)*principal d e c t := by
  by_cases hz : a.F t = 0
  · rw [h.p_eq _ ht,hz]; ring
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hz)
  have he := h.direct.exact_sq _ (Ioo_subset_Icc_self ht)
  rw [h.p_eq _ ht] at he ⊢
  linarith only [he]

end Reverse
end Vacuum.Fixed.Zonal.Change
