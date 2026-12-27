module

public import Vacuum.Fixed.MeasuredLabels
import Mathlib.Tactic.Linarith

/-!
# Projected equations from the measured motion of the labels

The only functional-analytic input concerning the angular
diffeomorphism is now that scalar transport acts on the order-k
space in both directions. Its distance from the identity is never
estimated as an operator on that space.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal Zonal.Change

variable {k l : ℕ} {z : Coeff} {u : Twist} {F : Family} {a : ℝ → ℝ}
    {Y : ℝ → ℝ → Axes} {U : ℝ → ℝ → Cuts} {G : ℝ → ℝ → Expansions}
    {r M : ℝ}

def Measured (k l : ℕ) (F : Family) (U : ℝ → ℝ → Cuts) (G : ℝ → ℝ → Expansions)
    (Y : ℝ → ℝ → Axes) (z : Coeff) (r M : ℝ) : Prop :=
  (∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      LabelData k (l/2) (F d ε) (U d ε) (G d ε) (Y d ε) (ε • z) (r*ε) d ∧
      ∀ x ∈ domain (ε • z) (r*ε) d,
        (F d ε x).metricError ≤ M * (ε^2 + d + ε^2*d)) ∧
    RayLimits F z r

theorem label_solutions (hk : 15 ≤ k) (hz : Target k z u) (hu : Test u.B)
    (hr : 0 < r) (hM : 0 ≤ M) (H : Measured k l F U G Y z r M) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) (u.scale ε) (ε • z) (r*ε) d := by
  obtain ⟨K,hK⟩ := budget l hk hz hu
  let P : Family := fun d ε => withLabels K (F d ε)
  refine angular_solutions (l := l) (F := P) (U := U) (G := G) (Y := Y) (k := k)
    (L := 1+‖z‖) (by omega) hz hr (le_add_of_nonneg_left zero_le_one) hM ?_
    (H.2.labels hK.pos)
  filter_upwards [H.1] with d hd
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := eventually_mem_nhdsWithin
  filter_upwards [hd,hpos] with ε he hp
  exact ⟨he.1.angular hK hp.le,he.2⟩

theorem cutoff_solutions (hk : 15 ≤ k) (ha : Cutoff a) (hz : Target k z (seed a))
    (hr : 0 < r) (hM : 0 ≤ M) (H : Measured k l F U G Y z r M) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) ((seed a).scale ε) (ε • z) (r*ε) d :=
  label_solutions hk hz (seed_test ha) hr hM H

end Vacuum.Fixed
