module

public import Vacuum.Fixed.MetricHigh
public import Vacuum.Fixed.ProjectedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From geometric records to the perturbative chart bounds

The three linear transports are specified by their moments in
one chart each. The norm estimate for the second curl now follows
directly from the smallness of the scalar conformal factor.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal
variable {k n : ℕ} {g : Profile} {z : Twist} {c x y : Coeff}
    {r : Relabel} {T : Charts} {p t : ℝ} {f h : ℝ → ℝ}

theorem Represents.add (h₁ : Represents k x f) (h₂ : Represents k y h)
    (hc : ContinuousOn f heights) (hd : ContinuousOn h heights) :
    Represents k (x+y) (fun t => f t+h t) := by
  intro i
  rw [map_add,moment_add hc hd,← h₁ i,← h₂ i]
  rfl

theorem Represents.sub (h₁ : Represents k x f) (h₂ : Represents k y h)
    (hc : ContinuousOn f heights) (hd : ContinuousOn h heights) :
    Represents k (x-y) (fun t => f t-h t) := by
  intro i
  rw [map_sub,moment_sub hc hd,← h₁ i,← h₂ i]
  rfl

theorem Represents.scale (h₁ : Represents k x f) (a : ℝ) :
    Represents k (a • x) (fun t => a*f t) := by
  intro i
  rw [map_smul,moment_scale,← h₁ i]
  rfl

theorem Estimate.bound {a : ℝ} (h : Estimate k f a) (hc : Represents k x f) : ‖x‖ ≤ a := by
  obtain ⟨u,hu,ha⟩ := h.coeff
  rwa [hc.unique hu]

def Transport (k : ℕ) (r : Relabel) (e : Coeff ≃ₗ[ℝ] Coeff) : Prop :=
  ∀ v, Represents k (e.symm v) (series k 0 v ∘ r.F)

theorem Transport.record {e : Coeff ≃ₗ[ℝ] Coeff} (u : Transport k r e)
    (hk : 3 ≤ k) (hr : r.Regular) (hf : ContinuousOn f heights) (hi : Invariant f)
    (hx : Represents k x f) : Represents k (e.symm x) (f ∘ r.F) :=
  (u x).congr fun _ ht => (hx.recover hk hf hi (hr.maps ht)).symm

/-- No operator estimate and no quantitative continuity of transport. -/
structure Record (k : ℕ) (T : Charts) (g : Profile) (r : Relabel) : Prop where
  first : ∀ x, Represents k (T.A x) (g.A (synthTwist k x))
  second : ∀ x, Represents k (T.B x) (g.B (synthTwist k x))
  back : Transport k r T.back

def metricScale (k n : ℕ) := max (metricBudget k n) (highBudget k)

theorem metricScale_nonneg (k n : ℕ) : 0 ≤ metricScale k n :=
  (highBudget_nonneg _).trans (le_max_right _ _)

structure MetricControl (k n : ℕ) (g : Profile) (p : ℝ) : Prop where
  scalar : g.Regular
  even : g.Even
  metric : ∃ c, Represents (k+2) c g.φ ∧ ‖c‖ ≤ 1 ∧ metricScale k n * ‖c‖ ≤ p

theorem MetricControl.B (u : MetricControl k n g p) (hk : 7 ≤ k)
    (hz : Target k x z) (hy : Represents k y (g.B z)) :
    ‖y - roundB x‖ ≤ p*‖x‖ := by
  obtain ⟨c,hc,hδ,hp⟩ := u.metric
  have hb := (metric_high u.scalar u.even hc hz hk hδ).bound
    (hy.sub (hz.regular.roundB_represents hz.curl)
      (u.scalar.b_cont hz.regular) hz.regular.b_cont)
  exact hb.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg c)).trans hp) (norm_nonneg x))

structure CompositionControl (k n : ℕ) (r : Relabel) (e : Coeff ≃ₗ[ℝ] Coeff) (t : ℝ) : Prop where
  labels : r.Regular
  angles : ∃ b, 0 ≤ b ∧ (∀ s ∈ heights, |r.F s-s| ≤ b) ∧ relabelBudget k n * b ≤ t
  anglesL : ∀ l : Band (n+1), ‖e (extend l) - extend l‖ ≤ t * ‖l‖

theorem Record.upper (hT : Record k T g r) (hk : 7 ≤ k)
    (u : MetricControl k n g p) (hr : CompositionControl k n r T.back t) :
    UpperRows k n T g r p t := by
  refine ⟨u.scalar,u.even,hr.labels,?_,hr.angles,
    fun x => u.B hk (synth_target hk _) (hT.second x),hr.anglesL,?_,?_⟩
  · obtain ⟨c,hc,_,hp⟩ := u.metric
    exact ⟨c,hc,(mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg c)).trans hp⟩
  · intro x
    have hz := synth_target hk x
    exact hT.back.record (by omega) hr.labels hz.regular.a_cont
      (hz.regular.even hz.odd).1 (roundA_represents hz.curl)
  intro x
  have hz := synth_target hk x
  exact hT.back.record (by omega) hr.labels (u.scalar.a_cont hz.regular)
    (u.scalar.even hz.regular u.even hz.odd).1 (hT.first x)

theorem Record.curl (hT : Record k T g r) (hk : 7 ≤ k)
    (u : MetricControl k n g p) (hr : r.Regular) (x : Coeff) :
    Represents k (T.markedB x) (g.B (synthTwist k x) ∘ r.F) := by
  have hz := synth_target hk x
  exact hT.back.record (by omega) hr (u.scalar.b_cont hz.regular)
    (u.scalar.even hz.regular u.even hz.odd).2 (hT.second x)

end Vacuum.Fixed.Zonal
