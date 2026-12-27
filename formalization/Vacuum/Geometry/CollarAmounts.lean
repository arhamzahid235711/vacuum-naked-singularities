module

public import Vacuum.Geometry.CollarFramePrice
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Positivity

/-! Uniform pointwise estimates for the five types of outer initial
masses in the frame bootstrap. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

inductive MassSlot
  | propagated | spin | long | coord (j : Slot) | shift (j : Slot)
  deriving Fintype, DecidableEq

def fee (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) : MassSlot → Vec → ℝ
  | .propagated => propagatedSize n M E f z
  | .spin => sumSq n (deltaSpin M E f z)
  | .long => sumSq n (deltaLong M E f z)
  | .coord j => sumSq n (deltaCoord E f z j)
  | .shift j => sumSq n (deltaLongCoord E f z j)

theorem fee_cont {n : ℕ} {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    {S : Set Vec} {e B : ℝ} (h : StepBudget n M E f z S e B)
    (i : MassSlot) : ContinuousOn (fee n M E f z i) S := by
  cases i with
  | propagated => exact h.propagated
  | spin => exact h.spin_domain.sum_cont
  | long => exact h.long_domain.sum_cont
  | coord j => exact (h.coord_domain j).sum_cont
  | shift j => exact (h.shift_domain j).sum_cont

namespace CollarPoint

variable {n : ℕ} {X Y : CollarPoint n → ℝ}

def Charged (F : CollarPoint n → ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ p, F p ≤ A * (p.e^2*(1+tiltSize n p.f p.z p.x))

theorem Charged.add (h : Charged X) (l : Charged Y) :
    Charged (fun p => X p + Y p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨D,hD,hd⟩ := l
  exact ⟨A+D,add_nonneg hA hD,fun p => (add_le_add (ha p) (hd p)).trans_eq (add_mul ..).symm⟩

theorem charge {F : CollarPoint n → Scalar} (h : Tame (ledger n) n 0 true F) :
    Charged (fun p => sumSq n (F p) p.x) := h.price

theorem charging (n : ℕ) (i : MassSlot) :
    Charged (fun p : CollarPoint n => fee n p.M p.E p.f p.z i p.x) := by
  cases i with
  | propagated =>
    exact (((charge (delta_boost n)).add (charge (delta_coord n 0))).add
      ((charge (delta_angle n (.inl rfl))).add (charge (delta_angle n (.inr rfl))))).add
        (charge (delta_trace n))
  | spin => exact charge (delta_spin n)
  | long => exact charge (delta_long n)
  | coord j => exact charge (delta_coord n j)
  | shift j => exact charge (delta_shift n j)

theorem charges (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i (p : CollarPoint n),
      fee n p.M p.E p.f p.z i p.x ≤ A * (p.e^2*(1+tiltSize n p.f p.z p.x)) := by
  choose C hC hc using (show ∀ i, ∃ A : ℝ, 0 ≤ A ∧ ∀ p : CollarPoint n,
      fee n p.M p.E p.f p.z i p.x ≤ A * (p.e^2*(1+tiltSize n p.f p.z p.x)) from charging n)
  obtain ⟨A,hA⟩ := Finite.exists_le C
  refine ⟨|A|,abs_nonneg _,fun i p => (hc i p).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((hA i).trans (le_abs_self _))
    (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (tiltSize_nonneg ..)))

end CollarPoint
end Vacuum.Geometry.Spin.Spherical.Launch
