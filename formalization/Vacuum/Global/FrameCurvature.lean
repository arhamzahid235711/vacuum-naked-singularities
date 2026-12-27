module

public import Vacuum.Global.FrameLimit

/-!
# A parallel coframe forces zero curvature at its base point

We need one derivative of the source connection. No derivative of
the extension's connection appears in this argument.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- Curvature on constant vector fields. The output is the vector
R(u,v)w, with the u derivative first. -/
def symbolCurvature (G : R4 → Symbol4) (z u v w : R4) : R4 :=
  fderiv ℝ G z u v w - fderiv ℝ G z v u w +
    G z u (G z v w) - G z v (G z u w)

def postOperator : End4 →L[ℝ] End4 →L[ℝ] End4 := ContinuousLinearMap.compL ℝ R4 R4 R4

namespace ParallelFrame
variable {G : R4 → Symbol4} {z : R4} {Q : R4 → End4} (h : ParallelFrame G z Q)

theorem rhs_reg {n : WithTop ℕ∞} (hq : ContDiffAt ℝ n Q z) (hg : ContDiffAt ℝ n G z) :
    ContDiffAt ℝ n (fun x => parallelRhs (Q x) (G x)) z := by
  have hc := (ContinuousLinearMap.contDiff (E := End4) (F := End4 →L[ℝ] End4) postOperator).contDiffAt.comp z hq
  exact hc.clm_comp hg

include h

theorem regular (hg : ContDiffAt ℝ 1 G z) : ContDiffAt ℝ 2 Q z := by
  obtain ⟨U,hU,hd⟩ := eventually_iff_exists_mem.mp h.eqn
  have h₀ : ContDiffAt ℝ 0 Q z :=
    contDiffAt_zero.mpr ⟨U,hU,fun y hy => (hd y hy).continuousAt.continuousWithinAt⟩
  have h₁ : ContDiffAt ℝ 1 Q z := by
    have hs := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := Q) (x := z) (n := 0)
    norm_num at hs
    exact hs.mpr ⟨_,⟨U,hU,hd⟩,rhs_reg h₀ (hg.of_le (by norm_num))⟩
  have hs := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := Q) (x := z) (n := 1)
  norm_num at hs
  exact hs.mpr ⟨_,⟨U,hU,hd⟩,rhs_reg h₁ hg⟩

theorem second (hg : ContDiffAt ℝ 1 G z) (u v w : R4) :
    fderiv ℝ (fderiv ℝ Q) z u v w = fderiv ℝ G z u v w + G z u (G z v w) := by
  have hq := (ContinuousLinearMap.hasFDerivAt (E := End4) (F := End4 →L[ℝ] End4) postOperator).comp z h.eqn.self_of_nhds
  have hd := (hq.clm_comp (hg.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fderiv ℝ Q) (h.eqn.mono fun _ hx => hx.fderiv)
  rw [hd.fderiv]
  change Q z (fderiv ℝ G z u v w) + Q z (G z u (G z v w)) = _
  rw [h.anchor]
  rfl

theorem flat (hg : ContDiffAt ℝ 1 G z) (u v w : R4) : symbolCurvature G z u v w = 0 := by
  have hh := congrArg (fun P : End4 => P w)
    (((h.regular hg).isSymmSndFDerivAt (by simp)).eq u v)
  change fderiv ℝ (fderiv ℝ Q) z u v w = fderiv ℝ (fderiv ℝ Q) z v u w at hh
  rw [h.second hg,h.second hg] at hh
  unfold symbolCurvature
  rw [show fderiv ℝ G z u v w = _ from eq_sub_of_add_eq hh]
  abel

end ParallelFrame
end Vacuum.Global
