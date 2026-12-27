module

public import Vacuum.Flow.Substitution
public import Vacuum.Flow.Static

/-!
# An auxiliary parameter independent of the differentiable variables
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

variable {p : X → E} {P : ι → X → E}

theorem Data.onStrip (h : Data l S n P p) :
    Base l a b S (fun i _ => P i) (fun _ => p) := by
  obtain ⟨hc,hi,hu⟩ := h.values
  have h0 : Base l a b S (fun i _ => P i) (fun _ => p) :=
    ⟨hc.comp continuousOn_snd (fun _ hz => hz.2),
      hi.mono fun _ hd => hd.comp continuousOn_snd (fun _ hz => hz.2),
      (hu.comp Prod.snd).mono (fun _ hz => hz.2)⟩
  exact h0

theorem Data.asJets (h : Data l S n P p) :
    Jets l a b S n (fun i _ => P i) (fun _ => p) := by
  induction n generalizing E with
  | zero => exact Jets.zero.mpr h.onStrip
  | succ n ih =>
    have hz : (0:ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl,le_rfl⟩
    obtain ⟨_,hf,hF,_⟩ := Jets.succ.mp h
    exact Jets.succ.mpr ⟨h.onStrip,fun _ _ => hf 0 hz,hF.mono fun _ hd _ _ => hd 0 hz,ih h.next⟩

theorem Data.derivativeOn (h : Data l S (n+1) P p) (hs : IsCompact S) :
    Data l S n (fun i => fderiv ℝ (P i)) (fderiv ℝ p) :=
  h.next.smooth (φ := Prod.snd) hs fun _ _ => contDiff_snd.contDiffAt


omit [NormedSpace ℝ E] [NormedSpace ℝ X] in
theorem Base.onlyTime {v : ℝ → E} (h : ContinuousOn v (Icc a b)) :
    Base l a b S (fun _ t _ => v t) (fun t _ => v t) := by
    have hc : ContinuousOn (Function.uncurry (fun t (_ : X) => v t)) (strip a b S) :=
      h.comp continuousOn_fst fun _ hz => hz.1
    have h₀ : Base l a b S (fun _ t _ => v t) (fun t _ => v t) :=
      ⟨hc,Eventually.of_forall fun _ => hc,tendstoUniformlyOn_iff.mpr fun _ he =>
        Eventually.of_forall fun _ _ _ => by simpa⟩
    exact h₀

theorem Jets.onlyTime {v : ℝ → E} (h : ContinuousOn v (Icc a b)) :
    Jets l a b S n (fun _ t _ => v t) (fun t _ => v t) := by
  induction n generalizing E with
  | zero => exact Jets.zero.mpr (Base.onlyTime h)
  | succ n ih =>
    have hd : Active a b S (fun t _ => v t) :=
      fun _ _ _ _ => Eventually.of_forall fun _ => differentiableAt_const _
    refine Jets.succ.mpr ⟨Base.onlyTime h,hd,Eventually.of_forall fun _ => hd,?_⟩
    have hv : first (fun t (_ : X) => v t) = fun t _ => (v t,0) := by
      funext t x
      exact Prod.ext rfl (hasFDerivAt_const _ _).fderiv
    rw [hv]
    exact ih (h.prodMk continuousOn_const)

end Vacuum.Flow
