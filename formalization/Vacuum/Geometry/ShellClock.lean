module

public import Vacuum.Geometry.ShellDamping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Chain rule for the physical weights v·H(u/v)·k(u/v). The horizontal
and outgoing variations of u are retained. This file makes no smallness
assumption on the physical chart or on its affine displacements.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex Filter
open scoped Topology

def ratio (u v : Vec → ℝ) (x : Vec) : ℝ := u x / v x

structure ChartAt (M : Lorentz) (E : Tetrad) (u v : Vec → ℝ) (x : Vec) : Prop
    extends FrameAt M E x where
  du : DifferentiableAt ℝ u x
  dv : DifferentiableAt ℝ v x
  positive : 0 < v x
  band : Band (ratio u v x)
  affine : D (E 0 x) u x = 1
  gradient : ∀ a, M.g x (E 0 x) a = -2 * D a v x

namespace Cutoff

variable (C : Cutoff)

def weights (u v : Vec → ℝ) (x : Vec) (i : Slot) := v x * C.F (ratio u v x) i

def shiftTerm (E : Tetrad) (u : Vec → ℝ) (x : Vec) (s : ℝ) (i : Slot) (a b : ℂ) :=
  C.dF s i * (D (E 1 x) u x * normSq a + D (E 2 x) u x * side₁ a b +
    D (E 3 x) u x * side₂ a b)

def shiftBulk (E : Tetrad) (u : Vec → ℝ) (x : Vec) (s : ℝ) (Y : Pack) (P : ℂ) :=
  ∑ i, C.shiftTerm E u x s i (Y i.castSucc) (secondSlot Y P i)

end Cutoff

/-- The model reciprocal radius in the rescaled shell. -/
def rescaled (v : ℝ) (U : Polar) : Polar := ⟨v*U.ρ,v*U.p,v*U.q⟩

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec}

namespace ChartAt

variable (h : ChartAt M E u v x)
include h

theorem v_normal (i : Slot) : D (E i x) v x = -normalGram 0 i / 2 := by
  have he := h.gradient (E i x)
  rw [h.here.gram] at he
  linear_combination he / 2

theorem ratio_diff : DifferentiableAt ℝ (ratio u v) x := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact h.du.fun_mul (h.dv.inv h.positive.ne')

theorem D_ratio (a : Vec) :
    v x * D a (ratio u v) x = D a u x - D a v x * ratio u v x := by
  have he : (fun y => v y * ratio u v y) =ᶠ[𝓝 x] u := by
    filter_upwards [h.dv.continuousAt.eventually (lt_mem_nhds h.positive)] with y hy
    exact mul_div_cancel₀ _ (show 0 < v y from hy).ne'
  have hd := D_congr he a
  rw [D_product h.dv h.ratio_diff] at hd
  linear_combination hd

theorem weight_diff (C : Cutoff) (i : Slot) :
    DifferentiableAt ℝ (fun y => C.weights u v y i) x :=
  h.dv.fun_mul ((C.F_deriv h.band.ne i).differentiableAt.comp x h.ratio_diff)

theorem weight_deriv (C : Cutoff) (a : Vec) (i : Slot) :
    D a (fun y => C.weights u v y i) x =
      D a v x * (C.F (ratio u v x) i - ratio u v x * C.dF (ratio u v x) i) +
      D a u x * C.dF (ratio u v x) i := by
  have hf := C.F_deriv h.band.ne i
  have hd : D a (fun y => C.F (ratio u v y) i) x =
      C.dF (ratio u v x) i * D a (ratio u v) x :=
    DFunLike.congr_fun (hf.comp_hasFDerivAt x h.ratio_diff.hasFDerivAt).fderiv a
  have he : DifferentiableAt ℝ (fun y => C.F (ratio u v y) i) x :=
    hf.differentiableAt.comp x h.ratio_diff
  unfold Cutoff.weights
  rw [D_product h.dv he,hd]
  linear_combination C.dF (ratio u v x) i * h.D_ratio a

theorem jet_split (C : Cutoff) (U : Polar) (i : Slot) (a b : ℂ) :
    (jet E (C.weights u v) x i).model U i a b =
      (C.baseJet (ratio u v x) i).model (rescaled (v x) U) i a b +
      C.shiftTerm E u x (ratio u v x) i a b := by
  simp only [WeightJet.model,WeightJet.derivative,jet,h.weight_deriv,h.v_normal,h.affine,
    C.jet_value,C.jet_L,C.jet_N,C.jet_e₁,C.jet_e₂,Polar.radial,rescaled,Cutoff.shiftTerm]
  simp [normalGram,Cutoff.weights]
  ring

theorem model_split (C : Cutoff) (U : Polar) (Y : Pack) (P : ℂ) :
    modelBulk (jet E (C.weights u v) x) U Y P =
      modelBulk (C.baseJet (ratio u v x)) (rescaled (v x) U) Y P +
        C.shiftBulk E u x (ratio u v x) Y P := by
  simp only [modelBulk,Cutoff.shiftBulk,h.jet_split,Finset.sum_add_distrib]

theorem rescaled_radius {U : Polar} (hr : (v x-u x)*U.ρ=1) :
    (1-ratio u v x)*(rescaled (v x) U).ρ=1 := by
  change (1-u x/v x)*(v x*U.ρ)=1
  rw [← mul_assoc,sub_mul,div_mul_cancel₀ _ h.positive.ne',one_mul,hr]

end ChartAt
end Vacuum.Geometry.Spin.Shell
