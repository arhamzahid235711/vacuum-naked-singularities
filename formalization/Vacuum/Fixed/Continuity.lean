module

public import Vacuum.Fixed.Strong

/-!
# Lower-order continuity of the projected inverse

Pass to the limit in the two *projected* equations. This needs
neither estimates on varying L nor a top-order composition limit.
Use compactness with uniqueness to remove subsequences.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
namespace Vacuum.Fixed

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- A bounded high-order output is continuous in the compact
topology if all its subsequential limits there are identified. -/
theorem lower_continuousOn_of_graph [FirstCountableTopology X]
    {F : X → Coeff} {j : ℕ} {z : Coeff} {r : ℝ}
    (hb : MapsTo F S (closedBall z r))
    (hg : ∀ {x : X} {w : ℕ → X} {v : Coeff}, x ∈ S → (∀ i, w i ∈ S) →
      Tendsto w atTop (𝓝[S] x) →
      Tendsto (fun i ↦ lower j (F (w i))) atTop (𝓝 (lower j v)) → v = F x) :
    ContinuousOn (fun x ↦ lower j (F x)) S := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro w x hw
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have h : ∀ i, lower j (F (w (σ i))) ∈ compactBall j z r :=
    fun i ↦ mem_image_of_mem _ (hb (w (σ i)).property)
  obtain ⟨_, ⟨v, -, rfl⟩, τ, hτ, hv⟩ := (compactBall_isCompact _ _ _).tendsto_subseq h
  have hs : Tendsto (fun i ↦ (w (σ (τ i))).val) atTop (𝓝[S] x.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_subtype_rng.mp hw).comp
      (hσ.comp hτ.tendsto_atTop), Eventually.of_forall fun _ ↦ Subtype.property _⟩
  have he : v = F x := hg x.property (fun _ ↦ Subtype.property _) hs hv
  subst v
  exact ⟨τ, hv⟩

namespace Charts

def markedA (T : Charts) : Coeff →ₗ[ℝ] Coeff := T.back.symm.toLinearMap.comp T.A

def markedB (T : Charts) : Coeff →ₗ[ℝ] Coeff := T.back.symm.toLinearMap.comp T.B

variable {T : X → Charts} {n : ℕ} {z : Coeff}

/-- Single-mode inputs for the two transported scalar operators
at the lower orders. -/
structure Control (T : X → Charts) (S : Set X) : Prop where
  first : ModeControl 1 S (fun x ↦ (T x).markedA)
  second : ModeControl 1 S (fun x ↦ (T x).markedB)

theorem Control.limit {x : X} {w : ℕ → X} {v : Coeff} {f : ℕ → Coeff}
    (H : Control T S) (hx : x ∈ S) (hw : Tendsto w atTop (𝓝[S] x))
    (hv : Tendsto (fun i ↦ lower 1 (f i)) atTop (𝓝 (lower 1 v)))
    (he : ∀ i, (T (w i)).Prescribed n z (f i)) : (T x).Prescribed n z v := by
  constructor
  · funext i
    apply tendsto_nhds_unique_of_eventuallyEq
      ((H.first.coord hx hw hv (i.val+1)).const_mul (freq (i.val+1) ^ 2))
      tendsto_const_nhds
    exact Eventually.of_forall fun m ↦ congrFun (he m).1 i
  · apply lp.ext
    funext i
    rw [high_apply, high_apply]
    split
    · rfl
    next hi =>
      apply tendsto_nhds_unique_of_eventuallyEq (H.second.coord hx hw hv i) tendsto_const_nhds
      refine Eventually.of_forall fun m ↦ ?_
      have h := congrArg (fun c : Coeff ↦ c i) (he m).2
      simp only [high_apply, ite_eq_right hi] at h
      exact h

/-- The twist component of the inverse, still at the high order. -/
def twist (T : Charts) (n : ℕ) (z : Coeff) : Coeff := (T.solve (T.rhs n z)).1

theorem Control.continuous_twist [FirstCountableTopology X] (H : Control T S)
    {p t : X → ℝ} {r : ℝ}
    (hn : ∀ x ∈ S, (T x).Near n (p x) (t x))
    (hs : ∀ x ∈ S, invBound n * (p x + t x) ≤ 1/2)
    (hb : MapsTo (fun x ↦ (T x).twist n z) S (closedBall z r)) :
    ContinuousOn (fun x ↦ lower 1 ((T x).twist n z)) S := by
  apply lower_continuousOn_of_graph hb
  intro x w v hx hm hw hv
  exact (hn x hx).unique_twist (hs x hx) (H.limit hx hw hv
    (fun i ↦ (hn _ (hm i)).solves_projections (hs _ (hm i)) z))

end Charts
end Vacuum.Fixed
