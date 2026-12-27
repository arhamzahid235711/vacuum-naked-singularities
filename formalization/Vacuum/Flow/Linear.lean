module

public import Vacuum.Flow.Remainder

/-!
# Forward solution of the linearized equations

The same finite-interval argument works for an operator-valued
variation. In particular its existence does not assume a differentiable
solution map.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {a b : ℝ} {A : ℝ → E →L[ℝ] E}

theorem linear [CompleteSpace E] (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (x : E) : ∃ v : ℝ → E, v a = x ∧ ∀ t ∈ Icc a b, HasDerivAt v (A t (v t)) t := by
  let g t := a + b - t
  let B := fun t => -A (g t)
  have hg : MapsTo g (Icc a b) (Icc a b) := by
    intro t ht
    exact ⟨by unfold g; linarith [ht.2],by unfold g; linarith [ht.1]⟩
  have hc : ContinuousOn B (Icc a b) :=
    (hA.comp (continuous_const.sub continuous_id).continuousOn hg).neg
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨u,hu,hs⟩ := Variation.variational hab hc
    (by positivity : (0:ℝ) < 1 + |M|) (fun _ ht => (hM _ ht).trans
      ((le_abs_self M).trans (by linarith))) x
  refine ⟨u ∘ g,by simp [g,hu],?_⟩
  intro t ht
  have hd : HasDerivAt g (-1) t := (hasDerivAt_id' t).const_sub _
  have hw := (hs _ (hg ht)).scomp t hd
  have hi : g (g t) = t := sub_sub_cancel _ _
  change HasDerivAt (u ∘ g) ((-1:ℝ) • -(A (g (g t)) (u (g t)))) t at hw
  simpa only [hi,neg_smul,one_smul,neg_neg,Function.comp_apply] using hw

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set E}
    {f : ℝ → E → E} {u : ℝ → E}

def variation (A : ℝ → E →L[ℝ] E) (v : ℝ → X →L[ℝ] E) (a b : ℝ) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt v ((A t).comp (v t)) (Icc a b) t

theorem variation.apply {v : ℝ → X →L[ℝ] E} (h : variation A v a b)
    (w : X) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => v t w) (A t (v t w)) (Icc a b) t := by
  have hw := (h _ ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w)
  simpa using hw

theorem variational [CompleteSpace E] (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (L : X →L[ℝ] E) : ∃ v : ℝ → X →L[ℝ] E, v a = L ∧ variation A v a b := by
  let B := (ContinuousLinearMap.compL ℝ X E E) ∘ A
  have hc : ContinuousOn B (Icc a b) :=
    (ContinuousLinearMap.compL ℝ X E E).continuous.comp_continuousOn hA
  obtain ⟨v,hv,hd⟩ := linear hab hc L
  exact ⟨v,hv,fun _ ht => (hd _ ht).hasDerivWithinAt⟩

end Vacuum.Flow
