module

public import Vacuum.Geometry.RoundTilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The zero-order part of the mixed shear estimate. A nonzero spin
field itself is recovered from its rotational derivatives. This
step fails at spin zero. No mean of the trace is required.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Transfer

open Calc Complex Set MeasureTheory
open scoped ContDiff

variable {m : ℝ} {n : ℕ} {K : Set Vec} {P : Claim}

theorem spin_base (hm : m ≠ 0) : FromTurns m 0 id := by
  have hr : FromTurns m 0 (turn (basis 2) m) :=
    Span.basic ⟨2,[],[],by simp [temporal],by simp,rfl⟩
  have hx : Calc.coeff (ax (basis 2)) := fun x _ => (turn_coeff _ m x ∞).1
  have hy : Calc.coeff (ay (basis 2)) := fun x _ => (turn_coeff _ m x ∞).2.1
  have hu := (turns_base m (.inl rfl)).mul hx
  have hv := (turns_base m (.inr rfl)).mul hy
  apply ((hr.sub (hu.add hv)).const_mul ((m * I : ℂ)⁻¹)).congr
  intro f x
  have hn : (m * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hm) I_ne_zero
  simp only [turn,add_sub_cancel_left,id_eq]
  have he : az (basis 2) m x = m * I := by simp [az,basis,phase]
  rw [he,inv_mul_cancel_left₀ hn]

theorem spin_inverse (hm : m ≠ 0) (I : List Slot) (h : I.length ≤ n) :
    FromTurns m n (iter I) := by
  have he : FromTurns m I.length (iter I) := by
    clear h
    induction I with
    | nil => exact spin_base hm
    | cons j I ih => exact turns_step ih j
  apply he.extend
  · intro f x _ hx
    unfold Repair.test at *
    exact hx.of_le (Nat.cast_le.mpr (by omega))
  · exact fun _ hf => Span.basic (rotated_weaken hf h)

theorem RotationBound.value (h : RotationBound m n K P) (hm : m ≠ 0)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
      slice u v (sumSq n f) ≤ C*d := by
  have he (J : List Slot) (hj : J ∈ bundle n) :=
    span_measured hc hk (spin_inverse hm J ((mem_bundle n J).mp hj)) (fun _ => h.atom)
  unfold Measured at he
  choose C hC hb using he
  refine ⟨∑ J ∈ (bundle n).attach, C J.val J.property,Finset.sum_nonneg fun J _ =>
    hC J.val J.property,fun f u v d ht hf hp => ?_⟩
  rw [slice_sumSq (hf.weaken (Nat.le_succ _)),← Finset.sum_attach (bundle n),Finset.sum_mul]
  exact Finset.sum_le_sum fun J _ => (hb J.val J.property f u v d ht hf hp).2

theorem RotationBound.shear (h : RotationBound 2 n K P)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
      slice u v (angularSum n f) + slice u v (sumSq n f) ≤ C*d := by
  obtain ⟨A,hA,ha⟩ := h.inverse hc hk
  obtain ⟨B,hB,hb⟩ := h.value (by norm_num) hc hk
  refine ⟨A+B,add_nonneg hA hB,fun f u v d ht hf hp => ?_⟩
  rw [add_mul]
  exact add_le_add (ha _ _ _ _ ht hf hp) (hb _ _ _ _ ht hf hp)

end Vacuum.Geometry.Spin.Spherical.Round.Transfer
