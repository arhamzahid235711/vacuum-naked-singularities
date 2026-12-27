module

public import Vacuum.Fixed.SquareMotion
import Mathlib.Tactic.Linarith

/-!
# Constructing the transport slot on each cap

No linear operator is part of the geometric hypothesis on the
change of labels. The operator is selected after the inverse
square has been measured, on the same trial domain.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal Zonal.Change

structure HeightData (k n : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (Y : Axes) (z : Coeff) (r d : ℝ) : Prop where
  cuts : TrialCuts k F U G z r d
  common : ∀ x ∈ domain z r d, (Y x).OnCut (U x)
  metric : ∀ x ∈ domain z r d, MetricControl k n (Y x).g (F x).metricError
  scalar : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).g.φ p.2) (domain z r d ×ˢ heights)
  height : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).r.F p.2) (domain z r d ×ˢ heights)
  regular : ∀ x ∈ domain z r d, (Y x).r.Regular
  equivariant : ∀ x ∈ domain z r d, (Y x).r.Equivariant
  square : ∀ x ∈ domain z r d, SquareMotion k (Y x).r (F x).angleError
  drift : ∀ x ∈ domain z r d, (Y x).p.Regular
  field : ∀ v c, inputs v c ∈ domain z r d → Target k v (Y (inputs v c)).z

def chartOfHeight (k : ℕ) (u : Relabel) (b : ℝ) : Coeff ≃ₗ[ℝ] Coeff := by
  classical
  exact if h : ∃ e, ∃ a : Axis k, a.d ≤ motionScale*b ∧ InverseAt k a u e then
    h.choose else LinearEquiv.refl ℝ Coeff

def withHeight (k : ℕ) (F : Inputs → Cap) (Y : Axes) (x : Inputs) : Cap :=
  {F x with
    charts := {(F x).charts with back := chartOfHeight k (Y x).r (F x).angleError}
    angleError := motionScale*(F x).angleError}

variable {k n : ℕ} {F : Inputs → Cap} {U : Cuts} {G : Expansions} {Y : Axes}
    {z : Coeff} {r d : ℝ}

theorem HeightData.label (h : HeightData k n F U G Y z r d) (hk : 15 ≤ k)
    (hb : ∀ x ∈ domain z r d, let b := motionScale*(F x).angleError
      b ≤ 1 ∧ Tiny (k-2) b) :
    LabelData k n (withHeight k F Y) U G Y z r d := by
  classical
  refine ⟨⟨h.cuts.trial,h.cuts.recording,h.cuts.stability⟩,h.common,h.metric,
    h.scalar,h.height,?_,h.equivariant,h.drift,h.field⟩
  intro x hx
  have hs := (h.square x hx).equivalence hk
    ⟨h.regular x hx,h.equivariant x hx,(h.common x hx).right⟩
    (hb x hx).1 (hb x hx).2
  unfold withHeight chartOfHeight
  rw [dite_eq_left hs]
  exact hs.choose_spec

end Vacuum.Fixed
