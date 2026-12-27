module

public import Vacuum.Fixed.HeightData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Both prescriptions from geometric label hypotheses

The motion estimate is the order-k norm of just one physical
scalar. No bound on displaced rough profiles and no linear
equivalence of arrays are inputs.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal Zonal.Change

def Heights (k l : ℕ) (F : Family) (U : ℝ → ℝ → Cuts) (G : ℝ → ℝ → Expansions)
    (Y : ℝ → ℝ → Axes) (z : Coeff) (r M : ℝ) : Prop :=
  (∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      HeightData k (l/2) (F d ε) (U d ε) (G d ε) (Y d ε) (ε • z) (r*ε) d ∧
      ∀ x ∈ domain (ε • z) (r*ε) d,
        (F d ε x).metricError ≤ M * (ε^2 + d + ε^2*d)) ∧
    RayLimits F z r

variable {k l : ℕ} {z : Coeff} {u : Twist} {F : Family} {a : ℝ → ℝ}
    {Y : ℝ → ℝ → Axes} {U : ℝ → ℝ → Cuts} {G : ℝ → ℝ → Expansions}
    {r M : ℝ}

theorem Heights.measured (h : Heights k l F U G Y z r M) (hk : 15 ≤ k) :
    Measured k l (fun d ε => withHeight k (F d ε) (Y d ε)) U G Y z r M := by
  obtain ⟨R,hR,ht⟩ := tiny_radius (k-2)
  have hs := h.2.labels motionScale_pos
  refine ⟨?_,hs.expansion,hs.angles⟩
  filter_upwards [h.1,hs.angles] with d hd hb
  filter_upwards [hd,hb (min 1 R) (lt_min zero_lt_one hR)] with ε he hu
  refine ⟨he.1.label hk ?_,he.2⟩
  intro x hx
  obtain ⟨hp,hq⟩ := le_min_iff.mp (hu x hx)
  exact ⟨hp,ht _ hq⟩

theorem height_solutions (hk : 15 ≤ k) (hz : Target k z u) (hu : Test u.B)
    (hr : 0 < r) (hM : 0 ≤ M) (H : Heights k l F U G Y z r M) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) (u.scale ε) (ε • z) (r*ε) d :=
  label_solutions (F := fun d ε => withHeight k (F d ε) (Y d ε)) hk hz hu hr hM (H.measured hk)

theorem physical_cutoff (hk : 15 ≤ k) (ha : Cutoff a) (hz : Target k z (seed a))
    (hr : 0 < r) (hM : 0 ≤ M) (H : Heights k l F U G Y z r M) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) ((seed a).scale ε) (ε • z) (r*ε) d :=
  height_solutions hk hz (seed_test ha) hr hM H

end Vacuum.Fixed
