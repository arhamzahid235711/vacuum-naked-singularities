module

public import Vacuum.Clock.Front

/-!
# Hessian of the profile at fixed affine parameter

The two terms are the original Hessian evaluated on two inverse
variations and the original gradient evaluated on the second variation.
There is no derivative of the original Hessian.
-/
@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Clock
open Band

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Oper (Z E : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Z →L[ℝ] E) × (Z →L[ℝ] Z →L[ℝ] E)

def chain (p : Oper Z E × Oper Z Z) :=
  ((ContinuousLinearMap.compL ℝ Z Z E) p.1.1).comp p.2.2 +
  ((ContinuousLinearMap.compL ℝ Z Z E).flip p.2.1).comp (p.1.2.comp p.2.1)

theorem chain_apply (p : Oper Z E × Oper Z Z) (v w : Z) :
    chain p v w = p.1.1 (p.2.2 v w) + p.1.2 (p.2.1 v) (p.2.1 w) := rfl

theorem chain_norm (p : Oper Z E × Oper Z Z) :
    ‖chain p‖ ≤ ‖p.1.1‖ * ‖p.2.2‖ + ‖p.1.2‖ * ‖p.2.1‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  rw [chain_apply]
  refine (norm_add_le _ _).trans ?_
  have ha := (p.1.1.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((p.2.2 v).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right
      (p.2.2.le_opNorm v) (norm_nonneg _))) (norm_nonneg _))
  have hb := ((p.1.2 (p.2.1 v)).le_opNorm (p.2.1 w)).trans (mul_le_mul
    ((p.1.2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (p.2.1.le_opNorm v) (norm_nonneg _))) (p.2.1.le_opNorm w) (norm_nonneg _)
        (by positivity))
  exact (add_le_add ha hb).trans_eq (by ring)

theorem chain_cont [FiniteDimensional ℝ Z] :
    Continuous (chain (Z := Z) (E := E)) := by
  refine continuous_clm_apply.mpr fun v => continuous_clm_apply.mpr fun w => ?_
  simp only [chain_apply]
  fun_prop


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {m M : ℝ} {h : ℝ × X → ℝ} {z : ℝ × X} {g : ℝ × X → E}

/-- This identity is local even at the rim of the closed band. In the
ambient neighbourhood one may lose differentiability of the profile.
At those points both sides are zero by local invertibility. -/
theorem Valid.germ (H : Valid K m M h) (hz : z ∈ cylinder K) :
    fderiv ℝ (g ∘ undo h) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ g (undo h w)).comp (fderiv ℝ (undo h) w) := by
  have hr := (undo_local (H.correct (H.maps hz))).2.2
  rw [H.recovers hz] at hr
  filter_upwards [hr] with w hw
  have hu := (undo_local hw.1).2.1.differentiableAt
  rw [hw.2] at hu
  by_cases hd : DifferentiableAt ℝ g (undo h w)
  · exact fderiv_comp w hd hu
  have hn : ¬DifferentiableAt ℝ (g ∘ undo h) w := by
    intro he
    have he' : DifferentiableAt ℝ (g ∘ undo h) (change h (undo h w)) := hw.2.symm ▸ he
    apply hd
    apply (he'.comp _ ((change_smooth (branch_good hw.1)).differentiableAt
      (by norm_num))).congr_of_eventuallyEq
    filter_upwards [(branch_open h).eventually_mem hw.1] with u hu
    simp only [Function.comp_apply,undo_change hu]
  simp [fderiv_zero_of_not_differentiableAt hd,fderiv_zero_of_not_differentiableAt hn]


def jetPair (g : Z → E) (z : Z) : Oper Z E :=
  (fderiv ℝ g z,fderiv ℝ (fderiv ℝ g) z)

theorem Valid.twice (H : Valid K m M h) (hz : z ∈ cylinder K)
    (hg : DifferentiableAt ℝ (fderiv ℝ g) (undo h z)) :
    HasFDerivAt (fderiv ℝ (g ∘ undo h))
      (chain (jetPair g (undo h z),jetPair (undo h) z)) z := by
  have hu := H.inverse_reg hz
  have ha := hg.hasFDerivAt.comp z (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hb := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  exact (ha.clm_comp hb).congr_of_eventuallyEq (H.germ hz)

theorem Valid.smooth (H : Valid K m M h) (hz : z ∈ cylinder K)
    (hg : ContDiffAt ℝ 1 (fderiv ℝ g) (undo h z)) :
    ContDiffAt ℝ 1 (fderiv ℝ (g ∘ undo h)) z := by
  have hu := H.inverse_reg hz
  exact ((hg.comp z (hu.of_le (by norm_num))).clm_comp
    (hu.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq (H.germ hz)

end Vacuum.Clock
