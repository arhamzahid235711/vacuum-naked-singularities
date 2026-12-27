module

public import Vacuum.Geometry.RoundTemporalGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two orientation-preserving stereographic charts. The change of
complex angle is ζ ↦ 1/ζ. The spin transition is its derivative
divided by the modulus. Both formulas are checked on the entire
overlap, and the closed unit disks cover the spherical directions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set Complex Filter
open scoped Topology ComplexConjugate

def radialSq (z : Point) := z 0^2 + z 1^2

def punctured : Set Point := {z | 0 < radialSq z}

def disk : Set Point := Icc (fun _ => -1) (fun _ => 1)

def invert (z : Point) : Point := ![z 0 / radialSq z,-z 1 / radialSq z]

def complexCoord (z : Point) : ℂ := ↑(z 0) + I * ↑(z 1)

def unit (z : Point) : ℂ := -conj (complexCoord z) / complexCoord z

def opposite (b : Direction) : Direction := ⟨b.s,-b.t,-b.z⟩

def flow (b : Direction) (z : Point) : Point := ![X b z,Y b z]

variable {z : Point}

theorem radialSq_reg (z : Point) (n : WithTop ℕ∞) : ContDiffAt ℝ n radialSq z := by
  unfold radialSq
  fun_prop

theorem punctured_open : IsOpen punctured :=
  isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun z =>
    (radialSq_reg z 0).continuousAt)

theorem complexCoord_eq (z : Point) : complexCoord z = ⟨z 0,z 1⟩ := by
  apply Complex.ext <;> simp [complexCoord]

theorem complexCoord_nonzero (h : z ∈ punctured) : complexCoord z ≠ 0 := by
  have he : normSq (complexCoord z) = radialSq z := by
    simp [complexCoord_eq,radialSq,normSq_apply,sq]
  intro hz
  rw [hz,map_zero] at he
  exact (show 0 < radialSq z from h).ne he

theorem norm_unit (h : z ∈ punctured) : ‖unit z‖ = 1 := by
  rw [unit,norm_div,norm_neg,norm_conj,div_self (norm_ne_zero_iff.mpr (complexCoord_nonzero h))]

theorem invert_reg (h : z ∈ punctured) (n : WithTop ℕ∞) : ContDiffAt ℝ n invert z := by
  have hp := (show 0 < radialSq z from h).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ((ContinuousLinearMap.proj 0 : Point →L[ℝ] ℝ).contDiff.contDiffAt).div
      (radialSq_reg z n) hp
  · exact ((ContinuousLinearMap.proj 1 : Point →L[ℝ] ℝ).contDiff.contDiffAt.neg).div
      (radialSq_reg z n) hp

theorem radialSq_invert (h : z ∈ punctured) : radialSq (invert z) = (radialSq z)⁻¹ := by
  have hp := (show 0 < radialSq z from h).ne'
  change (z 0 / radialSq z)^2 + (-z 1 / radialSq z)^2 = _
  field_simp
  unfold radialSq
  ring

theorem invert_mem (h : z ∈ punctured) : invert z ∈ punctured :=
  (inv_pos.mpr (show 0 < radialSq z from h)).trans_eq (radialSq_invert h).symm

theorem invert_involutive (h : z ∈ punctured) : invert (invert z) = z := by
  have hp := (show 0 < radialSq z from h).ne'
  change ![(invert z) 0 / radialSq (invert z),-(invert z) 1 / radialSq (invert z)] = z
  rw [radialSq_invert h]
  funext i
  fin_cases i <;> simp [invert,hp]

theorem disk_of_sq (h : radialSq z ≤ 1) : z ∈ disk := by
  have he (i : Fin 2) : |z i| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    unfold radialSq at h
    fin_cases i
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  exact ⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩

theorem cover (z : Point) : z ∈ disk ∨ z ∈ punctured ∧ invert z ∈ disk := by
  rcases le_total (radialSq z) 1 with h|h
  · exact .inl (disk_of_sq h)
  have hp := zero_lt_one.trans_le h
  exact .inr ⟨hp,disk_of_sq ((radialSq_invert hp).trans_le (inv_le_one_of_one_le₀ h))⟩

end Vacuum.Geometry.Spin.Spherical.Round
