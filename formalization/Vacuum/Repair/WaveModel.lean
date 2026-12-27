module

public import Vacuum.Repair.BlockSignal

/-!
# Second-order quasilinear waves and the algebraic content of the symmetric state
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

abbrev First (ι : Type*) := Axis → State ι
abbrev Inputs (ι : Type*) := State ι × First ι

structure Model (ι : Type*) where
  B : State ι → Shift
  C : State ι → Tensor
  F : ι → Inputs ι → ℝ

variable {ι : Type*} [Fintype ι] {Q : Model ι}

structure Background (Q : Model ι) : Prop where
  flatB : Q.B 0 = 0
  flatC : Q.C 0 = eye
  flatF : ∀ i, Q.F i 0 = 0
  base : ∀ᶠ u in 𝓝 (0 : State ι), Symmetric (Q.C u) ∧
    (∀ k, ContDiffAt ℝ ∞ (fun v => Q.B v k) u) ∧
    (∀ k j, ContDiffAt ℝ ∞ (fun v => Q.C v k j) u)
  regular : ∀ᶠ z in 𝓝 (0 : Inputs ι), ∀ i, ContDiffAt ℝ ∞ (Q.F i) z

def part (a : Tag) (u : State (Node ι)) : State ι := fun i => u (i,a)

def position := part (ι:=ι) fieldSlot
def velocity := part (ι:=ι) rateSlot
def weighted (d : Beam) := part (ι:=ι) (beamSlot d)

def recovered (u : State (Node ι)) : First ι
  | none => velocity u
  | some k => (2:ℝ) • weighted (.inl k) u

def inputs (u : State (Node ι)) : Inputs ι := (position u, recovered u)

omit [Fintype ι] in
lemma inputs_zero : inputs (0 : State (Node ι)) = 0 := by
  apply Prod.ext
  · rfl
  funext d i
  cases d <;> simp [inputs,recovered,velocity,weighted,part]

lemma smooth_part (a : Tag) : ContDiff ℝ ∞ (part (ι:=ι) a) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) (i,a)

lemma smooth_inputs : ContDiff ℝ ∞ (inputs (ι:=ι)) := by
  apply (smooth_part _).prodMk
  rw [contDiff_pi]
  rintro (_|k)
  · exact smooth_part _
  exact (smooth_part _).const_smul (2:ℝ)

namespace Model
variable (Q)

def scale (d : Beam) (v : State ι) := multiplier (Q.C v) d

def variation (d : Beam) (v w : State ι) := fderiv ℝ (Q.scale d) v w

def raw (d : Beam) (u : State (Node ι)) :=
  (Q.scale d (position u))⁻¹ • weighted d u

def A (k : Index) (i j : Node ι) (u : State (Node ι)) :=
  blocks ι (block (Q.B (position u)) (Q.C (position u))) k i j

def correction (d : Beam) (i : ι) (u : State (Node ι)) :=
  Q.variation d (position u) (Q.raw d u) * weighted d u i

def source (i : Node ι) (u : State (Node ι)) : ℝ :=
  match i.2 with
  | none => velocity u i.1
  | some none => Q.F i.1 (inputs u) - ∑ d, Q.correction d i.1 u
  | some (some d) => Q.variation d (position u) (velocity u) * Q.raw d u i.1

lemma source_zero (h : Background Q) (i : Node ι) : Q.source i 0 = 0 := by
  rcases i with ⟨i,_|(_|d)⟩
  · rfl
  · simp [source,inputs_zero,h.flatF,correction,weighted,part]
  simp [source,raw,weighted,part]

end Model

end Hyper
end Vacuum.Repair
