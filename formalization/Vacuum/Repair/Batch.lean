module

public import Vacuum.Repair.WaveCoefficient

/-!
# The family of all admissible time-step inputs at a given derivative order
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure Batch (ι : Type*) [Fintype ι] (p : ℕ) (R r M : ℝ) where
  U : Field ι
  τ : ℝ
  pos : 0 < τ
  small : τ ≤ 1
  slice : Slice R U
  range : ∀ x, ‖atPoint U x‖ ≤ r
  low : ∀ (w : Word), w.length+3 ≤ p → ∀ i x, |jet w (U i) x| ≤ M

namespace Batch

variable {ι : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ}

def energyScale (q : Batch ι p R r M) := size p q.U

def crudeScale (q : Batch ι p R r M) := q.energyScale / q.τ

def field (i : ι) : Fields (Batch ι p R r M) := fun q => q.U i

def centralField (k : Index) (i : ι) : Fields (Batch ι p R r M) :=
  fun q => central q.τ k (q.U i)

def eval (f : State ι → ℝ) : Fields (Batch ι p R r M) := fun q => f ∘ atPoint q.U

lemma scale_nonneg (q : Batch ι p R r M) : 0 ≤ q.energyScale := size_nonneg _ _

lemma scale_le (q : Batch ι p R r M) : q.energyScale ≤ q.crudeScale :=
  (le_div_iff₀ q.pos).mpr (mul_le_of_le_one_right q.scale_nonneg q.small)

lemma field_nice (i : ι) : Nice (Ω := Batch ι p R r M) (field i) :=
  fun q => q.slice.smooth i

lemma field_control (i : ι) (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) energyScale (partJet w (field i)) := by
  refine ⟨1,zero_le_one,fun q => ?_⟩
  rw [one_mul]
  exact q.slice.l2 w hw i

lemma field_sup (i : ι) (w : Word) (hw : w.length+3 ≤ p) :
    SupBound (Ω := Batch ι p R r M) (partJet w (field i)) :=
  ⟨(field_nice i).jet w, max M 0,le_max_right _ _,fun q x =>
    (q.low w hw i x).trans (le_max_left _ _)⟩

lemma central_nice (k : Index) (i : ι) :
    Nice (Ω := Batch ι p R r M) (centralField k i) :=
  fun q => ((q.slice.test i).central q.τ k).smooth

lemma central_control (k : Index) (i : ι) (w : Word) (hw : w.length < p) :
    Controlled (Ω := Batch ι p R r M) energyScale (partJet w (centralField k i)) := by
  refine ⟨1,zero_le_one,fun q => ?_⟩
  rw [one_mul,partJet,centralField,central_jet (q.slice.smooth i)]
  exact ((q.slice.test i).jets w).central_bound (q.slice.l2 (k::w) hw i) q.pos

lemma central_crude (k : Index) (i : ι) (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) crudeScale (partJet w (centralField k i)) := by
  refine ⟨1,zero_le_one,fun q => ?_⟩
  rw [one_mul,partJet,centralField,central_jet (q.slice.smooth i)]
  exact (q.slice.l2 w hw i).central_crude q.pos k

lemma central_sup_bound (k : Index) (i : ι) (w : Word) (hw : w.length+4 ≤ p) :
    SupBound (Ω := Batch ι p R r M) (partJet w (centralField k i)) := by
  refine ⟨(central_nice k i).jet w,max M 0,le_max_right _ _,fun q x => ?_⟩
  rw [partJet,centralField,central_jet (q.slice.smooth i)]
  exact (central_sup ((jet_smooth (q.slice.smooth i) w).differentiable (by simp))
    (i := k) (q.low (k::w) hw i) q.pos x).trans (le_max_left _ _)

lemma eval_nice {f : State ι → ℝ} (h : Coeff r f) :
    Nice (Ω := Batch ι p R r M) (eval f) := fun q => h.comp q.slice q.range

lemma eval_chain {f : State ι → ℝ} (h : Coeff r f) (k : Index) :
    partJet (Ω := Batch ι p R r M) [k] (eval f) = fun q x =>
      ∑ i, (eval (componentD f i) * partJet [k] (field i) : Fields (Batch ι p R r M)) q x :=
  funext fun q => h.chain q.slice q.range k

end Batch

end Wave
end Vacuum.Repair
