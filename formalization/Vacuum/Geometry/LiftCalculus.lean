module

public import Vacuum.Geometry.InfinitesimalFrame
public import Vacuum.Geometry.SpinRepresentation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Continuous linear and bilinear realizations of the spin representation
and symbol. Differentiation is the real Fréchet derivative of the
measured component arrays.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Complex

theorem action_right_smul (r : ℝ) (A : Mat) (Y : Pack) :
    action A (r • Y) = r • action A Y := by
  funext i
  fin_cases i <;> simp [action,term,real_smul,next,prev] <;> ring

def actL : Mat →L[ℝ] Pack →L[ℝ] Pack :=
  (LinearMap.mk₂ ℝ action action_add action_smul action_right
    action_right_smul).toContinuousBilinearMap

def symL : Jet →L[ℝ] Rows :=
  LinearMap.toContinuousLinearMap
    { toFun := symbol, map_add' := symbol_add, map_smul' := symbol_smul }

theorem actL_apply (A : Mat) (Y : Pack) : actL A Y = action A Y := rfl

theorem symL_apply (T : Jet) : symL T = symbol T := rfl

variable {x : Vec} {A : Vec → Mat} {Y : Vec → Pack} {T : Vec → Jet}

theorem D_pi {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec → ι → V} (v : Vec) (hf : DifferentiableAt ℝ f x) (i : ι) :
    D v f x i = D v (fun y => f y i) x := by
  rw [D,D,fderiv_apply hf]
  rfl

theorem Diff.differentiableAt (h : Diff A x) : DifferentiableAt ℝ A x :=
  differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h i)

theorem Diff.dMat (h : Diff A x) (v : Vec) : D v A x = Lie.dMat A v x := by
  funext i j
  rw [D_pi v h.differentiableAt,D_pi v (differentiableAt_pi.mp h.differentiableAt i)]
  rfl

theorem action_diff (ha : Diff A x) (hy : DifferentiableAt ℝ Y x) :
    DifferentiableAt ℝ (fun y => action (A y) (Y y)) x :=
  (actL.differentiableAt.comp x ha.differentiableAt).clm_apply hy

theorem D_action (v : Vec) (ha : Diff A x) (hy : DifferentiableAt ℝ Y x) :
    D v (fun y => action (A y) (Y y)) x =
      action (dMat A v x) (Y x) + action (A x) (D v Y x) := by
  change D v (fun y => (actL ∘ A) y (Y y)) x = _
  rw [D_apply v (actL.differentiableAt.comp x ha.differentiableAt) hy,
    D_comp _ actL.differentiableAt ha.differentiableAt,ha.dMat]
  simp only [D,ContinuousLinearMap.fderiv,Function.comp_apply,actL_apply]

theorem D_symbol (v : Vec) (ht : DifferentiableAt ℝ T x) :
    D v (fun y => symbol (T y)) x = symbol (D v T x) := by
  change D v (symL ∘ T) x = _
  rw [D_comp _ symL.differentiableAt ht]
  simp only [D,ContinuousLinearMap.fderiv,symL_apply]

theorem action_zero (Y : Pack) : action 0 Y = 0 := by
  change actL 0 Y = 0
  rw [map_zero]; rfl

theorem action_regular {n : WithTop ℕ∞} (ha : ContDiffAt ℝ n A x) (hy : ContDiffAt ℝ n Y x) :
    ContDiffAt ℝ n (fun y => action (A y) (Y y)) x :=
  (actL.contDiff.contDiffAt.comp x ha).clm_apply hy

end Vacuum.Geometry.Spin.Lie
