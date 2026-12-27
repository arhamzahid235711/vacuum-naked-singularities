module

public import Vacuum.Geometry.RoundOverlap
public import Vacuum.Geometry.DyadTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
The angular atlas transition in the actual signed optical chart.
The temporal conormal fields are preserved exactly. In particular,
iteration does not introduce derivatives of the phase or of the
transverse coordinate change.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Filter Complex
open scoped Topology

def angles : Vec →L[ℝ] Point where
  toFun x := ![x 2,x 3]
  map_add' := by intro x y; funext i; fin_cases i <;> rfl
  map_smul' := by intro t x; funext i; fin_cases i <;> rfl
  cont := by fun_prop

def axial : Vec →L[ℝ] Vec where
  toFun x := ![x 0,x 1,0,0]
  map_add' := by intro x y; funext i; fin_cases i <;> simp
  map_smul' := by intro t x; funext i; fin_cases i <;> simp
  cont := by fun_prop

def changeChart (x : Vec) := axial x + injection (invert (angles x))

def changePhase (x : Vec) := unit (angles x)

theorem angle_place (u v : ℝ) (z : Point) : angles (place u v z) = z := by
  funext i
  fin_cases i <;> rfl

theorem transition (u v : ℝ) (z : Point) :
    changeChart (place u v z) = place u v (invert z) := by
  rw [changeChart,angle_place]
  change ![u,v,0,0] + place 0 0 (invert z) = _
  funext i
  fin_cases i <;> simp [place]

variable {x : Vec} {i : Slot} {n : WithTop ℕ∞}

theorem chart_smooth (h : angles x ∈ punctured) (n : WithTop ℕ∞) : ContDiffAt ℝ n changeChart x :=
  axial.contDiff.contDiffAt.add (injection.contDiff.contDiffAt.comp x
    ((invert_reg h n).comp x angles.contDiff.contDiffAt))

theorem angles_zero (hi : Normal i) (x : Vec) : angles (conormal i x) = 0 := by
  funext j
  change (![_,_] : Point) j = _
  rcases hi with rfl|rfl <;> fin_cases j <;> simp [conormal]

theorem chart_jet (h : angles x ∈ punctured) (hi : Normal i) :
    D (conormal i x) changeChart x = conormal i (changeChart x) := by
  have ht := (invert_reg h 1).differentiableAt one_ne_zero
  have he : changeChart = fun y => axial y + (injection ∘ (invert ∘ angles)) y := rfl
  rw [he,D_add _ axial.differentiableAt (injection.differentiableAt.comp x
    (ht.comp x angles.differentiableAt)),D_comp _ injection.differentiableAt
      (ht.comp x angles.differentiableAt),D_comp _ ht angles.differentiableAt]
  simp only [D,ContinuousLinearMap.fderiv,angles_zero hi,map_zero,add_zero]
  change axial (conormal i x) = conormal i (changeChart x)
  rcases hi with rfl|rfl
  · have hh : changeChart x 0 = x 0 := by
      change x 0 + (0:ℝ) = x 0
      simp
    simp [conormal,hh]
    funext j
    fin_cases j <;> rfl
  · simp [conormal]
    funext j
    fin_cases j <;> rfl

theorem phase_jet (h : angles x ∈ punctured) (hi : Normal i) (m : ℕ) :
    D (conormal i x) (fun y => changePhase y ^ m) x = 0 := by
  have hd : DifferentiableAt ℝ (fun z => unit z ^ m) (angles x) := (unit_diff h).pow m
  change D _ ((fun z => unit z ^ m) ∘ angles) x = _
  rw [D_comp _ hd angles.differentiableAt]
  simp [D,angles_zero hi]

end Vacuum.Geometry.Spin.Spherical.Round
