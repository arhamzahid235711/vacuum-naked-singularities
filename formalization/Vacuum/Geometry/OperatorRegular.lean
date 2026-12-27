module

public import Vacuum.Geometry.DefectCost
import Mathlib.Tactic.FinCases

/-!
Qualitative regularity needed for commutator identities. These
differentiability orders do not enter the constants in the estimates.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Filter
open scoped Topology ContDiff

variable {n : WithTop ℕ∞} {M : Lorentz} {E : Tetrad} {x : Vec}
    {Y : Vec → Pack} {P : Vec → ℂ}

theorem omega_regular (h : FrameTwo M E x) (hg : ContDiffAt ℝ (n+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ (n+1) (E i) x) (i : Slot) :
    ContDiffAt ℝ n (omega M E i) x := by
  have hr := rot_regular h.here.inside hg he
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro k
  fin_cases k
  · exact ((hr i j 1).neg.div_const 2).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_N i j)
  · exact ((hr i j 0).neg.div_const 2).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_L i j)
  · exact (hr i j 2).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_e i j (Or.inl rfl))
  · exact (hr i j 3).congr_of_eventuallyEq
      (h.frame_near.mono fun _ hy => hy.raised_e i j (Or.inr rfl))

theorem principal_regular (hy : ContDiffAt ℝ (n+1) Y x)
    (he : ∀ i, ContDiffAt ℝ n (E i) x) :
    ContDiffAt ℝ n (principalPart E Y) x :=
  symL.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i => (hy.fderiv_right le_rfl).clm_apply (he i))

theorem algebraic_regular (h : FrameTwo M E x) (hg : ContDiffAt ℝ (n+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ (n+1) (E i) x) (hy : ContDiffAt ℝ n Y x) :
    ContDiffAt ℝ n (fun y => algebraic M E y (Y y)) x :=
  symL.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i => action_regular (omega_regular h hg he i) hy)

end Vacuum.Geometry.Spin.Lie

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter
open scoped Topology

variable {x : Vec} {R S : Vec → Lie.Rows}

theorem RowsDiff {n : ℕ} (hr : ContDiffAt ℝ n R x) : rowInputs.regular n R x := by
  rintro ⟨b,i⟩
  cases b
  · exact contDiffAt_pi.mp hr.snd i
  · exact contDiffAt_pi.mp hr.fst i

theorem transport_diff (J : List Mode) (hx : x ∈ patch)
    (hr : ContDiffAt ℝ (↑(J.length+1:ℕ)) R x) :
    DifferentiableAt ℝ (Lie.transported (words J) R) x :=
  (row_filtration J).diff hx (RowsDiff hr)

theorem transport_add (J : List Mode) (hx : x ∈ patch)
    (hr : ContDiffAt ℝ J.length R x) (hs : ContDiffAt ℝ J.length S x) :
    Lie.transported (words J) (fun y => R y + S y) x =
      Lie.transported (words J) R x + Lie.transported (words J) S x := by
  induction J generalizing x with
  | nil => rfl
  | cons m J ih =>
    have he : Lie.transported (words J) (fun y => R y + S y) =ᶠ[𝓝 x]
        (fun y => Lie.transported (words J) R y + Lie.transported (words J) S y) := by
      filter_upwards [hr.eventually (Inputs.finite _),hs.eventually (Inputs.finite _),
        patch_open.eventually_mem hx] with y ha hb hy
      exact ih hy (ha.of_le (Nat.cast_le.mpr (by simp))) (hb.of_le (Nat.cast_le.mpr (by simp)))
    exact (Lie.rows_congr m.generator he).trans
      (m.generator.rows_add (transport_diff J hx hr) (transport_diff J hx hs))

theorem transport_sub (J : List Mode) (hx : x ∈ patch)
    (hr : ContDiffAt ℝ J.length R x) (hs : ContDiffAt ℝ J.length S x) :
    Lie.transported (words J) (fun y => R y - S y) x =
      Lie.transported (words J) R x - Lie.transported (words J) S x := by
  rw [eq_sub_iff_add_eq,← transport_add J hx (hr.sub hs) hs]
  simp

end Vacuum.Geometry.Spin.Spherical.Calc
