module

public import Vacuum.Geometry.ConormalWeight

/-!
A graded conormal calculus. Grade is the curvature slot number, or
the pair number in the equation bundle. Raising it costs one factor u.
The derivative order is independent of this filtration.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter
open scoped Topology

structure Scale (Q : Type*) where
  test : ℕ → Test Q
  atoms : ℕ → ℕ → Atoms Q
  covers : ∀ n, Covers (test (n+1)) (test n)
  regular : ∀ n h f, atoms n h f → DiffOn (test (n+1)) f
  persist : ∀ n h f, atoms n h f → Span (test (n+1)) (atoms (n+1) h) f
  step : ∀ n h f, atoms n h f → ∀ i, Span (test (n+1)) (atoms (n+1) h)
    (fun q => du i (f q))
  lower : ∀ n h f, atoms n (h+1) f → Span (test n) (atoms n h) f
  raise : ∀ n h f, atoms n h f → Span (test n) (atoms n (h+1)) (fun q x => U x * f q x)

variable {Q : Type*} {B : Scale Q} {n h : ℕ} {f : Family Q}

abbrev Level (B : Scale Q) (n h : ℕ) := Span (B.test n) (B.atoms n h)

theorem Level.diff (hf : Level B n h f) : DiffOn (B.test (n+1)) f :=
  Span.diff hf (B.covers n) (B.regular n h)

theorem Level.persist (hf : Level B n h f) : Level B (n+1) h f :=
  Span.extend hf (B.covers n).admits (B.persist n h)

theorem Level.step (hf : Level B n h f) (i : Slot) : Level B (n+1) h (fun q => du i (f q)) :=
  Span.derivative hf (B.covers n) (B.regular n h) (B.persist n h) (B.step n h) i

theorem Level.move (hf : Level B n h f) (m : Mode) :
    Level B (n+1) h (fun q x => D (m.vector x) (f q) x) :=
  Span.move hf (B.covers n) (B.regular n h) (B.persist n h) (B.step n h) m

theorem Level.lower (hf : Level B n (h+1) f) : Level B n h f :=
  Span.widen hf (B.lower n h)

theorem Level.raise (hf : Level B n h f) :
    Level B n (h+1) (fun q x => U x * f q x) :=
  Span.u_extend hf (B.raise n h)

/-- Arbitrary data of scalar slots with assigned grades. -/
structure Inputs (Q ι : Type*) where
  field : ι → Family Q
  grade : ι → ℕ

namespace Inputs

variable {ι : Type*} (J : Inputs Q ι)

def regular (n : ℕ) (q : Q) (x : Vec) : Prop :=
  ∀ i, ContDiffAt ℝ n (J.field i q) x

def basic (n h : ℕ) (f : Family Q) : Prop :=
  ∃ i I, I.length ≤ n ∧ f = weight (h - J.grade i) (fun q => iter I (J.field i q))

theorem finite (n : ℕ) : (↑n : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by simp

theorem covered [Finite ι] (n : ℕ) : Covers (J.regular (n+1)) (J.regular n) := by
  intro q x _ hr
  refine eventually_all.mpr fun i => ?_
  exact ((hr i).of_le (Nat.cast_le.mpr (Nat.le_succ n))).eventually (finite n)

theorem regular_atom (n h : ℕ) (f : Family Q) (hb : J.basic n h f) :
    DiffOn (J.regular (n+1)) f := by
  obtain ⟨i,I,hi,rfl⟩ := hb
  exact DiffOn.weighted (fun q _ _ hq => iter_diff I (hq i) (by omega)) _

theorem step_atom (n h : ℕ) (f : Family Q) (hb : J.basic n h f) (j : Slot) :
    Span (J.regular (n+1)) (J.basic (n+1) h) (fun q => du j (f q)) := by
  obtain ⟨i,I,hi,rfl⟩ := hb
  let k := h - J.grade i
  let g : Family Q := fun q => iter I (J.field i q)
  have h₁ : J.basic (n+1) h (weight k g) := ⟨i,I,by omega,rfl⟩
  have h₂ : J.basic (n+1) h (weight k (fun q => du j (g q))) :=
    ⟨i,j::I,by simp [hi],rfl⟩
  apply ((Span.basic h₁).const_mul (if j=0 then (k:ℂ) else 0) |>.add (Span.basic h₂)).eq
  intro q x hx hr
  exact (du_weight (f:=g) hx (iter_diff I (hr i) (by omega)) k j).symm

def scale [Finite ι] : Scale Q where
  test := J.regular
  atoms := J.basic
  covers := J.covered
  regular := J.regular_atom
  persist := by
    rintro n h _ ⟨i,I,hi,rfl⟩
    exact Span.basic ⟨i,I,by omega,rfl⟩
  step := J.step_atom
  lower := by
    rintro n h _ ⟨i,I,hi,rfl⟩
    apply Span.more_weight (k:=h-J.grade i) _ (by omega)
    exact Span.basic ⟨i,I,hi,rfl⟩
  raise := by
    rintro n h _ ⟨i,I,hi,rfl⟩
    let g : Family Q := fun q => iter I (J.field i q)
    have ha : J.basic n (h+1) (weight (h+1-J.grade i) g) := ⟨i,I,hi,rfl⟩
    apply Span.congr (Span.more_weight (Span.basic ha) (l:=h-J.grade i+1) (by omega))
    exact fun q x => (weight_succ _ _ q x).symm

theorem original [Finite ι] (i : ι) : Level J.scale 0 (J.grade i) (J.field i) := by
  apply Span.basic
  exact ⟨i,[],by simp,by simp [iter,weight_zero]⟩

end Inputs
end Vacuum.Geometry.Spin.Spherical.Calc
