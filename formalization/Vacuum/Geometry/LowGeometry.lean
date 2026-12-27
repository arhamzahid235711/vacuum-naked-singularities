module

public import Vacuum.Geometry.NonlinearShell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Recover the exact order-zero frame and connection bounds required by
the physical multiplier from the low part of (9). In particular no
independent divergence or shift assumption remains.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Shell Complex Set

variable {n : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec} {ε : ℝ}

structure GeometrySmall (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) (ε : ℝ) : Prop where
  annular : Annular x
  nonneg : 0 ≤ ε
  bound : geometrySum n M E x ≤ ε^2

namespace GeometrySmall

variable (h : GeometrySmall n M E x ε)
include h

theorem drift (i j : Slot) : |velocity E i j x| ≤ ε := by
  have hh := Defect.velocitySum_ge (velocity E) (i,j) x (I:=[]) (n:=n) (Nat.zero_le _)
  have ht : Defect.velocitySum n (velocity E) x ≤ geometrySum n M E x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sumSq_nonneg ..)
  have he := hh.trans (ht.trans h.bound)
  simp only [Defect.velocities,iter,normSq_ofReal] at he
  exact le_of_sq_le_sq (by rw [sq_abs,sq]; exact he) h.nonneg

theorem component (i : Entry) :
    ‖connectionField M E i x‖ ≤ ε*mag (-i.exponent) x := by
  have ht := (sumSq_ge (I:=[]) (n:=n) (Nat.zero_le _) (scaledField M E i) x).trans
    ((geometrySum_ge _ _ _ _ _).trans h.bound)
  have he : ‖scaledField M E i x‖ ≤ ε :=
    le_of_sq_le_sq (by rw [← normSq_eq_norm_sq]; exact ht) h.nonneg
  simp only [scaledField,norm_mul,radial,norm_real,Real.norm_eq_abs,abs_of_nonneg (mag_nonneg ..)] at he
  have hu := mul_le_mul_of_nonneg_right he (mag_nonneg (-i.exponent) x)
  rw [mul_comm,← mul_assoc,mag_cancel h.annular,one_mul] at hu
  exact hu

theorem scaled (i : Entry) :
    x 1 * ‖connectionField M E i x‖ ≤ 2*ε*mag (-i.exponent) x := by
  rw [mul_assoc]
  exact mul_le_mul h.annular.scale.2 (h.component _) (norm_nonneg _) (by norm_num)

theorem shift (i : Slot) (hi : i ≠ 0) :
    |D (E i x) (coord 0) x| ≤ 2 * ε * |x 0/x 1| := by
  have hn : field i x 0 = 0 := by
    fin_cases i <;> first | exact (hi rfl).elim | simp [field]
  have hu := h.drift i 0
  simp only [velocity,Pi.sub_apply,hn,sub_zero,↓reduceIte,abs_div] at hu
  have hb := (div_le_iff₀ (abs_pos.mpr h.annular.off)).mp hu
  have hv := h.annular.inside.2
  simp only [D,ContinuousLinearMap.fderiv,abs_div,abs_of_pos hv]
  change |E i x 0| ≤ _
  rw [← mul_div_assoc,le_div_iff₀ hv]
  apply (mul_le_mul hb h.annular.scale.2 hv.le (mul_nonneg h.nonneg (abs_nonneg _))).trans_eq
  ring

theorem close :
    SmallGeometry M E (coord 0) (coord 1) x (polar x) (2*ε) := by
  refine ⟨mul_nonneg (by norm_num) h.nonneg,h.shift 1 (by decide),h.shift 2 (by decide),
    h.shift 3 (by decide),?_,?_,?_,?_⟩
  · have he := h.scaled .AL
    simp only [Entry.exponent,neg_zero,mag_zero,mul_one] at he
    exact he
  · have he := h.scaled .Cm
    simp only [Entry.exponent,neg_zero,mag_zero,mul_one] at he
    exact he
  · have he := h.scaled .Abar
    simp only [Entry.exponent,neg_zero,mag_zero,mul_one] at he
    exact he
  · exact h.scaled .Bbar

theorem angular (hs : ε ≤ 1) {B : ℝ} (hb : |speed x| ≤ B) :
    AngularBound E x (2*(1+B)) := by
  intro i hi j hj
  have ht : |field i x j| ≤ B := by
    have hn := (abs_nonneg _).trans hb
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [field,hb,hn]
  have hj' : j ≠ 0 := by rcases hj with rfl|rfl <;> decide
  have hv := h.drift i j
  simp only [velocity,ite_eq_right hj',Pi.sub_apply] at hv
  have hp := abs_sub_le (E i x j) (field i x j) 0
  simp only [sub_zero] at hp
  rw [abs_mul,abs_of_pos h.annular.inside.2]
  exact mul_le_mul h.annular.scale.2
    (hp.trans (add_le_add (hv.trans hs) ht)) (abs_nonneg _) (by norm_num)

end GeometrySmall
end Vacuum.Geometry.Spin.Spherical.Calc
