module

public import Vacuum.Repair.SecondOrder

/-!
# Linear waves on an arbitrary smooth background with a controlled signal cone
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

abbrev DriftField := Event → Shift
abbrev SpatialField := Event → Tensor

structure Causal (T : ℝ) (p : Space) (R c : ℝ) (B : DriftField) (C : SpatialField) : Prop where
  shift : ∀ k, Regular T p R (fun z => B z k)
  spatial : ∀ k l, Regular T p R (fun z => C z k l)
  positive : ∀ z ∈ cyl T p R, Admissible (C z)
  speed : 0 ≤ c
  signal : ∀ z ∈ cyl T p R, Signal c (block (B z) (C z))

def speedField (C : SpatialField) (d : Beam) : Spacetime := fun z => multiplier (C z) d

def liftedState {ι : Type*} (C : SpatialField) (U : Column ι) : Column (Node ι) := fun i =>
  match i.2 with
  | none => U i.1
  | some none => td (U i.1)
  | some (some d) => speedField C d * along d (U i.1)

def tensorField (ι : Type*) (B : DriftField) (C : SpatialField) : Coefficients (Node ι) :=
  fun k i j z => blocks ι (block (B z) (C z)) k i j

variable {T R c : ℝ} {p : Space} {z : Event} {B : DriftField} {C : SpatialField}

namespace Causal
variable (h : Causal T p R c B C)
include h

lemma multiplier_reg (d : Beam) : Regular T p R (speedField C d) :=
  fun z hz => multiplier_regular (F:=C) (fun i j => h.spatial i j z hz) (h.positive z hz) d

lemma reciprocal_reg (d : Beam) : Regular T p R (fun z => (speedField C d z)⁻¹) :=
  fun z hz => (h.multiplier_reg d z hz).inv ((h.positive z hz).positive d).ne'

lemma directional (d : Beam) : Regular T p R (along d (speedField C d)) :=
  fun z hz => along_smooth (h.multiplier_reg d z hz) d

lemma principal (ι : Type*) (k : Index) (i j : Node ι) :
    Regular T p R (tensorField ι B C k i j) := by
  classical
  intro z hz
  change ContDiffAt ℝ ∞ (fun y =>
    if i.1 = j.1 then block (B y) (C y) k i.2 j.2 else 0) z
  by_cases he : i.1 = j.1
  · simp only [he,↓reduceIte]
    exact regular_block (B:=B) (C:=C) (fun k => h.shift k z hz)
      (fun k l => h.spatial k l z hz) (h.positive z hz) k i.2 j.2
  simp only [he,↓reduceIte]
  exact contDiffAt_const

lemma lift_regular {ι : Type*} {U : Column ι} (hu : ∀ i, Regular T p R (U i)) :
    ∀ i, Regular T p R (liftedState C U i) := by
  rintro ⟨i,_|(_|d)⟩
  · exact hu i
  · exact (hu i).time
  exact (h.multiplier_reg d).mul (fun z hz => along_smooth (hu i z hz) d)

end Causal

variable {ι : Type*} [Fintype ι] {U : Column ι} {Q : Model ι}

omit [Fintype ι] in
lemma Solution.causal (h : Solution Q T p R U) :
    Causal T p R 2 (Q.B ∘ evaluate U) (Q.C ∘ evaluate U) :=
  ⟨h.smooth_B,h.smooth_C,fun z hz => (h.symbol z hz).1,zero_le_two,
    fun z hz => (h.symbol z hz).2⟩

lemma tensor_row (B : DriftField) (C : SpatialField) (U : Column ι)
    (i : ι) (a : Tag) (z : Event) :
    act (tensorField ι B C) (liftedState C U) (i,a) z =
      ∑ b, ∑ k, block (B z) (C z) k a b * sd k (liftedState C U (i,b)) z :=
  blocks_act (block (B z) (C z)) i a (fun j k => sd k (liftedState C U j) z)

end Hyper
end Vacuum.Repair
