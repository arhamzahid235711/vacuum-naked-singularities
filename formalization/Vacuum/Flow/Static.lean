module

public import Vacuum.Flow.Classical

/-!
# Fixed smooth frame coefficients in the jet calculus
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


theorem Data.static {p : X → E} (h : ∀ x ∈ S, ContDiffAt ℝ n p x) :
    Data l S n (fun _ => p) p := by
  have hc : ContinuousOn p S := fun _ hx => (h _ hx).continuousAt.continuousWithinAt
  have h0 : Data l S 0 (fun _ => p) p :=
    Data.of_continuous hc (Eventually.of_forall fun _ => hc)
      (tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa)
  clear hc
  induction n generalizing E with
  | zero => exact h0
  | succ n ih =>
    simp only [Nat.cast_succ] at h
    have hm : Active 0 0 S (fun _ => p) :=
      fun _ _ _ hx => ((h _ hx).eventually (by simp)).mono
        fun _ hu => hu.differentiableAt (by simp)
    have hd : ∀ x ∈ S, ContDiffAt ℝ n (seed p) x :=
      fun _ hx => ((h _ hx).of_le (by simp)).prodMk ((h _ hx).fderiv_right le_rfl)
    have hc : ContinuousOn (seed p) S :=
      fun _ hx => (hd _ hx).continuousAt.continuousWithinAt
    refine Jets.succ.mpr ⟨h0.base,hm,Eventually.of_forall fun _ => hm,ih hd ?_⟩
    exact Data.of_continuous hc (Eventually.of_forall fun _ => hc)
      (tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa)

end Vacuum.Flow
