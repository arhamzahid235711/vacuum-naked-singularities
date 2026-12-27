module

public import Vacuum.Geometry.NormalAlgebra
import Mathlib.Tactic.Abel

/-!
The admissible error terms for commuting the exceptional source NP.
Within pair zero only, an ordinary normal derivative with at most n−1
further conormal derivatives is allowed. All other outputs contain
only conormal derivatives through n.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Repair

open Filter
open scoped Topology

def test (n : ℕ) (P : Scalar) (x : Vec) := ContDiffAt ℝ (↑(n+1:ℕ)) P x

def raw (I : List Slot) (P : Scalar) := normal (iter I P)

def terms (n h : ℕ) (f : Family Scalar) : Prop :=
  (∃ I : List Slot, I.length ≤ n ∧ f = iter I) ∨
    (h=0 ∧ ∃ I : List Slot, I.length < n ∧ f = raw I)

theorem regular (n h : ℕ) (f : Family Scalar) (hf : terms n h f) :
    DiffOn (test (n+1)) f := by
  intro P x _ hp
  unfold test at hp
  rcases hf with ⟨I,hi,rfl⟩ | ⟨_,I,hi,rfl⟩
  · exact iter_diff I hp (by omega)
  · exact (normal_reg (iter_reg I hp (n:=2) (by omega)) (n:=1)
      (by decide)).differentiableAt (by simp)

theorem derivative (n h : ℕ) (f : Family Scalar) (hf : terms n h f) (j : Slot) :
    Span (test (n+1)) (terms (n+1) h) (fun P => du j (f P)) := by
  rcases hf with ⟨I,hi,rfl⟩ | ⟨rfl,I,hi,rfl⟩
  · exact Span.basic (Or.inl ⟨j::I,by simp [hi],rfl⟩)
  · have h₁ : terms (n+1) 0 (raw (j::I)) := Or.inr ⟨rfl,_,by simp [hi],rfl⟩
    have h₂ : Span (test (n+1)) (terms (n+1) 0)
        (fun P x => if j=0 then raw I P x else 0) := by
      by_cases hj : j=0
      · simp only [hj,ite_true]
        exact Span.basic (Or.inr ⟨rfl,I,by omega,rfl⟩)
      · simp only [ite_eq_right hj]
        exact Span.zero
    apply ((Span.basic h₁).sub h₂).eq
    intro P x _ hp
    unfold test at hp
    have hr := iter_reg I hp (n:=2) (by omega)
    rw [Nat.cast_ofNat] at hr
    unfold raw
    rw [iter,normal_du hr]
    abel

theorem lower (n h : ℕ) (f : Family Scalar) (hf : terms n (h+1) f) :
    Span (test n) (terms n h) f := by
  rcases hf with hf|⟨hc,_⟩
  · exact Span.basic (Or.inl hf)
  · omega

theorem raise (n h : ℕ) (f : Family Scalar) (hf : terms n h f) :
    Span (test n) (terms n (h+1)) (fun P x => U x * f P x) := by
  rcases hf with hf|⟨_,I,hi,rfl⟩
  · have he : terms n (h+1) f := Or.inl hf
    exact (Span.basic he).mul coeff.front
  · have he : terms n (h+1) (iter (0::I)) := Or.inl ⟨_,by simp; omega,rfl⟩
    exact (Span.basic he).congr (fun P x => (normal_u (iter I P) x).symm)

def scale : Scale Scalar where
  test := test
  atoms := terms
  covers := by
    intro n P x _ hp
    unfold test at *
    exact (hp.of_le (Nat.cast_le.mpr (Nat.le_succ _))).eventually (Inputs.finite _)
  regular := regular
  persist := by
    intro n h f hf
    rcases hf with ⟨I,hi,rfl⟩|⟨rfl,I,hi,rfl⟩
    · exact Span.basic (Or.inl ⟨I,by omega,rfl⟩)
    · exact Span.basic (Or.inr ⟨rfl,I,by omega,rfl⟩)
  step := derivative
  lower := lower
  raise := raise

variable {n : ℕ} {f : Family Scalar}

theorem plain (hf : ScalarBound n f) (h : ℕ) : Level scale n h f := by
  apply Span.extend hf
  · intro P x _ hp i
    exact (show ContDiffAt ℝ (↑(n+1:ℕ)) P x from hp).of_le (Nat.cast_le.mpr (Nat.le_succ n))
  · rintro _ ⟨i,I,hi,rfl⟩
    exact Span.basic (Or.inl ⟨I,hi,by simp [scalar,weight_zero]⟩)

theorem normal_term (hf : ScalarBound n f) :
    Level scale (n+1) 0 (fun P => normal (f P)) := by
  have he : Admits (test (n+1)) (scalar.regular (n+1)) :=
    fun P x _ hp _ => (show ContDiffAt ℝ (↑(n+1+1:ℕ)) P x from hp).of_le
      (Nat.cast_le.mpr (Nat.le_succ _))
  apply Span.normal hf
  · exact fun P x hx hp => scalar.covered n P x hx (he P x hx hp)
  · intro g hg P x hx hp
    exact scalar.regular_atom n 0 g hg P x hx (he P x hx hp)
  · rintro _ ⟨i,I,hi,rfl⟩
    exact Span.basic (Or.inl ⟨I,by omega,by simp [scalar,weight_zero]⟩)
  · rintro _ ⟨i,I,hi,rfl⟩
    exact Span.basic (Or.inr ⟨rfl,I,by omega,by simp [scalar,weight_zero]; rfl⟩)

theorem u_normal_term (hf : ScalarBound n f) (h : ℕ) :
    Level scale (n+1) h (fun P x => U x * normal (f P) x) :=
  (plain (Level.step hf 0) h).congr (fun P x => (normal_u (f P) x).symm)

end Vacuum.Geometry.Spin.Spherical.Calc.Repair
