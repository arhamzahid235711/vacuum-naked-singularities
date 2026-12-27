module

public import Vacuum.Fixed.ChartAssembly

/-!
# Both prescriptions with the intrinsic metric estimate

The hypotheses retain the action of the angular relabelling on the
finite scalar band and on the one prescribed smooth target. They do
not require any estimate or continuity for an unknown curl operator.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal

theorem angular_solutions {k l : ℕ} {z : Coeff} {u : Twist} {F : Family}
    {Y : ℝ → ℝ → Axes} {U : ℝ → ℝ → Cuts} {G : ℝ → ℝ → Expansions}
    {r L M : ℝ} (hk : 8 ≤ k) (hu : Target k z u)
    (hr : 0 < r) (hL : ‖z‖ ≤ L) (hM : 0 ≤ M)
    (H : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      AngularData k (l/2) (F d ε) (U d ε) (G d ε) (Y d ε) (ε • z) (r*ε) d (L*ε) ∧
      ∀ x ∈ domain (ε • z) (r*ε) d,
        (F d ε x).metricError ≤ M * (ε^2 + d + ε^2*d))
    (A : RayLimits F z r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) (u.scale ε) (ε • z) (r*ε) d := by
  let P : Family := fun d ε => assemble (l/2) (by omega : 7 ≤ k) (F d ε) (Y d ε)
  exact cap_solutions (l := l) (F := P) (U := U) (G := G) (Y := Y) hk hu hr hL hM
    (H.mono fun _ hd => hd.mono fun _ he => ⟨he.1.trial (by omega),he.2⟩)
    ⟨A.expansion,A.angles⟩

end Vacuum.Fixed
