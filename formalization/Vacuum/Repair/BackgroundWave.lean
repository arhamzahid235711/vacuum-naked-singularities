module

public import Vacuum.Repair.SmoothTriangle

/-!
# A symmetric reduction for quasilinear waves with arbitrary time and space dependence
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

abbrev Base (ι : Type) := Event × State ι
abbrev Mark := Option Axis
abbrev Slot (ι : Type) := ι × Mark
abbrev Level (ι : Type) := Base (Slot ι)
abbrev qSlot : Mark := none
abbrev tSlot : Mark := some none
abbrev dSlot (k : Index) : Mark := some (some k)

structure Equation (ι : Type) where
  B : Base ι → Shift
  C : Base ι → Tensor
  F : ι → Event × Inputs ι → ℝ

variable {ι : Type} [Fintype ι]

def head (a : Mark) (u : State (Slot ι)) : State ι := fun i => u (i,a)

def base (w : Level ι) : Base ι := (w.1,head qSlot w.2)

def matrix (B : Shift) (L : Tensor) (k : Index) : Mark → Mark → ℝ
  | some none, some none => 2 * B k
  | some none, some (some d) => L d k
  | some (some d), some none => L d k
  | _, _ => 0

theorem matrix_symm (B : Shift) (L : Tensor) (k : Index) (a b : Mark) :
    matrix B L k a b = matrix B L k b a := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rfl

namespace Equation

variable (Q : Equation ι)

def L (d k : Index) (v : Base ι) := Tri.frame (Q.C v) d k
def R (k d : Index) (v : Base ι) := Tri.dual (Q.C v) k d

def slope (w : Level ι) : First ι
  | none => head tSlot w.2
  | some k => fun i => ∑ d, Q.R k d (base w) * head (dSlot d) w.2 i

def jetAt (w : Level ι) : Event × Inputs ι := (w.1,(head qSlot w.2,Q.slope w))

def vary (d j : Index) (a : Axis) (w : Level ι) : ℝ :=
  fderiv ℝ (Q.L d j) (base w) (direction a,Q.slope w a)

def lower (d : Index) (a : Axis) (i : ι) (w : Level ι) : ℝ :=
  ∑ j, Q.vary d j a w * Q.slope w (some j) i

def adjust (i : ι) (w : Level ι) : ℝ :=
  ∑ d, ∑ k, Q.L d k (base w) * Q.lower d (some k) i w

def A (k : Index) (i j : Slot ι) (w : Level ι) : ℝ := by
  classical
  exact if i.1 = j.1 then matrix (Q.B (base w)) (Tri.frame (Q.C (base w))) k i.2 j.2 else 0

def source (i : Slot ι) (w : Level ι) : ℝ :=
  match i.2 with
  | none => head tSlot w.2 i.1
  | some none => Q.F i.1 (Q.jetAt w) - Q.adjust i.1 w
  | some (some d) => Q.lower d none i.1 w

def system : Quasi (Slot ι) := ⟨Q.A,Q.source⟩

omit [Fintype ι] in
theorem symm (k : Index) (i j : Slot ι) (w : Level ι) : Q.A k i j w = Q.A k j i w := by
  classical
  by_cases he : i.1 = j.1
  · simp only [A,he,↓reduceIte,matrix_symm _ _ k i.2 j.2]
  simp [A,he,Ne.symm he]

omit [Fintype ι] in
lemma slope_zero (p : Event) : Q.slope (p,0) = 0 := by
  funext k i
  cases k <;> simp [slope,head]

omit [Fintype ι] in
lemma jet_zero (p : Event) : Q.jetAt (p,0) = (p,0) := by
  rw [jetAt,Q.slope_zero]
  rfl

omit [Fintype ι] in
lemma source_zero {p : Event} (hf : ∀ i, Q.F i (p,0) = 0) (i : Slot ι) :
    Q.source i (p,0) = 0 := by
  rcases i with ⟨i,_|(_|d)⟩
  · rfl
  · simp [source,jet_zero,hf,adjust,lower,slope_zero]
  simp [source,lower,slope_zero]

def principal (v : Base ι) : Prop :=
  (∀ k, ContDiffAt ℝ ∞ (fun y => Q.B y k) v) ∧ Tri.Smooth Q.C v

def suitable (w : Level ι) : Prop :=
  Q.principal (base w) ∧ ∀ i, ContDiffAt ℝ ∞ (Q.F i) (Q.jetAt w)

structure Background (p : Event) : Prop where
  positive : Tri.Positive (Q.C (p,0))
  leading : ∀ᶠ v in 𝓝 (p,(0 : State ι)), Symmetric (Q.C v) ∧
    (∀ k, ContDiffAt ℝ ∞ (fun y => Q.B y k) v) ∧
    (∀ k j, ContDiffAt ℝ ∞ (fun y => Q.C y k j) v)
  regular : ∀ᶠ ξ in 𝓝 (p,(0 : Inputs ι)), ∀ i, ContDiffAt ℝ ∞ (Q.F i) ξ
  stationary : ∀ᶠ z in 𝓝 p, ∀ i, Q.F i (z,0) = 0

end Equation
end LocalWave
end Vacuum.Repair
