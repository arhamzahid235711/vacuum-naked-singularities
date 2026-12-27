module

public import Vacuum.Geometry.MaxwellDivergence
public import Vacuum.Geometry.ParallelFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Divergence with the Levi-Civita connection in coordinate and null frames.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

namespace Lorentz

variable (M : Lorentz) {x : Vec} {X Y : Vec → Vec} {f : Vec → ℝ}

theorem div_add (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    M.divergence (fun y => X y + Y y) x = M.divergence X x + M.divergence Y x := by
  simp only [divergence,cov,D_add _ hX hY,map_add,Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem div_weight (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) :
    M.divergence (fun y => f y • X y) x =
      f x * M.divergence X x + D (X x) f x := by
  have hd : (∑ i, D (axis i) f x * X x i) = D (X x) f x :=
    sum_diagonal _ _
  simp only [divergence,cov,D_smul _ hf hX,map_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hd]
  ring

/-- Total covariant derivative, linear in the direction. -/
def nabla (X : Vec → Vec) (x : Vec) : Vec →ₗ[ℝ] Vec where
  toFun u := M.cov id u X x
  map_add' := by
    intro a b
    simp [cov,D,map_add]
    abel
  map_smul' := by
    intro a b
    simp [cov,D,smul_add]

end Lorentz

namespace Spin

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem NullAt.divergence (h : NullAt M E x) (a : Slot) :
    M.divergence (E a) x =
      -(rot M E 0 a 1 x + rot M E 1 a 0 x) / 2 + rot M E 2 a 2 x + rot M E 3 a 3 x := by
  have e := h.screen.trace h.partner (M.nabla (E a) x)
  rw [Fin.sum_univ_two, M.screenDual_apply, M.screenDual_apply, h.unit] at e
  simp [Fin.sum_univ_two, screenVectors] at e
  have hs (u v : Slot) :
      M.g x (E u x) (M.nabla (E a) x (E v x)) = rot M E v a u x :=
    M.g_symm h.inside _ _
  rw [hs,hs,hs,hs] at e
  change ∑ i, M.nabla (E a) x (axis i) i = _
  linear_combination e

theorem FrameAt.div_N (h : FrameAt M E x) (hp : ParallelN M E x) :
    M.divergence (E 0) x = trN M E x := by
  rw [h.here.divergence,h.diag,hp.rot_zero]
  simp [trN]

theorem FrameAt.div_L (h : FrameAt M E x) :
    M.divergence (E 1) x = -boost M E 1 x + trL M E x := by
  rw [h.here.divergence,h.diag,h.skew 1 1 0]
  unfold boost trL
  ring

theorem OpticalAt.div_e (h : OpticalAt M E x) (i : Slot) :
    M.divergence (E i) x =
      -boost M E i x + rot M E 2 i 2 x + rot M E 3 i 3 x := by
  rw [h.here.divergence,h.parallel_here.rot_zero,h.skew 1 i 0,h.nL]
  ring

end Spin
end Vacuum.Geometry
