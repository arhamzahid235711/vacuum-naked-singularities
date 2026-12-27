module

public import Vacuum.Geometry.ConormalProjection
import Mathlib.Tactic.Abel

/-!
The allowed bad terms are derivatives of NP of strictly lower order.
Moving N to the right costs no increase of this order.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Repair

open Filter
open scoped Topology

def ordinary (n : ℕ) (f : Family Scalar) : Prop :=
  ∃ J : List Slot, J.length ≤ n ∧ f = fun P => iter J (normal P)

theorem ordinary_inc (n k : ℕ) (h : n ≤ k) {f : Family Scalar}
    (hf : Span (test n) (ordinary n) f) : Span (test k) (ordinary k) f := by
  apply hf.extend
  · intro P x _ hp
    exact hp.of_le (Nat.cast_le.mpr (by omega))
  · rintro _ ⟨J,hJ,rfl⟩
    exact Span.basic ⟨J,hJ.trans h,rfl⟩

theorem ordinary_step {n : ℕ} {f : Family Scalar} (hf : Span (test n) (ordinary n) f)
    (i : Slot) : Span (test (n+1)) (ordinary (n+1)) (fun P => du i (f P)) := by
  apply hf.axis_step i (scale.covers n)
  · rintro _ ⟨J,hJ,rfl⟩ P x _ hp
    exact iter_diff J (normal_reg hp (n:=n+1) (by omega)) (by omega)
  · rintro _ ⟨J,hJ,rfl⟩
    exact Span.basic ⟨J,by omega,rfl⟩
  · rintro _ ⟨J,hJ,rfl⟩
    exact Span.basic ⟨i::J,by simp [hJ],rfl⟩

theorem raw_ordinary (I : List Slot) : Span (test I.length) (ordinary I.length) (raw I) := by
  induction I with
  | nil => exact Span.basic ⟨[],by simp,rfl⟩
  | cons i I ih =>
    have hm : Span (test (I.length+1)) (ordinary (I.length+1))
        (fun P x => if i=0 then raw I P x else 0) := by
      by_cases hi : i=0
      · simp only [hi,ite_true]; exact ordinary_inc _ _ (Nat.le_succ _) ih
      · simp only [ite_eq_right hi]; exact Span.zero
    apply ((ordinary_step ih i).add hm).eq
    intro P x _ hp
    have he := iter_reg I hp (n:=2) (by omega)
    rw [Nat.cast_ofNat] at he
    exact (normal_du he i).symm

theorem corrected_terms {n : ℕ} {f : Family Scalar} (i : Slot)
    (h : Level scale n i.val f) :
    Span (test n) (fun g => (∃ I : List Slot, I.length ≤ n ∧ g = iter I) ∨
      (i=0 ∧ ∃ J : List Slot, J.length < n ∧ g = fun P => iter J (normal P))) f := by
  apply h.widen
  intro g hg
  rcases hg with hg | ⟨hi,I,hI,rfl⟩
  · exact Span.basic (Or.inl hg)
  · apply (raw_ordinary I).extend
    · intro P x _ hp
      change test n P x at hp
      exact hp.of_le (Nat.cast_le.mpr (by omega))
    · rintro _ ⟨J,hJ,rfl⟩
      exact Span.basic (Or.inr ⟨Fin.ext hi,J,hJ.trans_lt hI,rfl⟩)

end Vacuum.Geometry.Spin.Spherical.Calc.Repair
