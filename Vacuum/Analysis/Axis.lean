module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Axial flows on the unit sphere

Work in the ambient space so that there is no polar coordinate
singularity. The axial rotation field and height gradient both vanish
at each pole. No estimate divides by either of their lengths there.
-/

@[expose] public section
noncomputable section
open InnerProductSpace

namespace Vacuum.Axial

abbrev Space := EuclideanSpace ℝ (Fin 3)

def axis : Space := !₂[0,0,1]
def height (y : Space) := ⟪axis,y⟫_ℝ
def radius (x : ℝ) := 1 - x^2

def turn : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
  { toFun := fun y => !₂[-y 1,y 0,0]
    map_add' := by
      intro y z
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := by
      intro c y
      ext i
      fin_cases i <;> simp }

theorem turn_apply (y : Space) : turn y = !₂[-y 1,y 0,0] := rfl

theorem skew (y z : Space) : ⟪turn y,z⟫_ℝ = -⟪y,turn z⟫_ℝ := by
  simp [turn_apply, PiLp.inner_apply, Fin.sum_univ_succ]

theorem turn_axis : turn axis = 0 := by
  ext i
  fin_cases i <;> simp [axis,turn_apply]

theorem unit_axis : ‖axis‖^2 = 1 := by
  simp [EuclideanSpace.norm_sq_eq, axis, Fin.sum_univ_succ]

theorem turn_norm (y : Space) : ‖turn y‖^2 = ‖y‖^2 - (height y)^2 := by
  simp [height, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, turn_apply, axis, Fin.sum_univ_succ]
  ring

theorem gram (y v : Space) :
    ⟪turn y,v⟫_ℝ^2 = (‖y‖^2 - (height y)^2) * (‖v‖^2 - (height v)^2)
      - (⟪y,v⟫_ℝ - height y * height v)^2 := by
  simp [height, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, turn_apply, axis, Fin.sum_univ_succ]
  ring

structure Tangent (y v : Space) : Prop where
  unit : ‖y‖^2 = 1
  orth : ⟪y,v⟫_ℝ = 0

variable {y v : Space}

theorem Tangent.decompose (h : Tangent y v) :
    radius (height y) * ‖v‖^2 = (height v)^2 + ⟪turn y,v⟫_ℝ^2 := by
  rw [gram,h.unit,h.orth,radius]
  ring

theorem Tangent.range (h : Tangent y v) :
    |height y| ≤ 1 ∧ 0 ≤ radius (height y) ∧ radius (height y) ≤ 1 := by
  have hn : 0 ≤ 1 - (height y)^2 := by rw [← h.unit, ← turn_norm]; positivity
  exact ⟨abs_le.mpr ⟨by nlinarith,by nlinarith⟩,hn,sub_le_self _ (sq_nonneg _)⟩

theorem Tangent.turn_bound (h : Tangent y v) : ‖turn y‖ ≤ 1 := by
  nlinarith [turn_norm y,h.unit,sq_nonneg (height y)]

theorem orthogonal (y : Space) : ⟪y,turn y⟫_ℝ = 0 := by
  linarith [skew y y,real_inner_comm y (turn y)]

theorem horizontal (y : Space) : ⟪axis,turn y⟫_ℝ = 0 := by
  have h := skew axis y
  simpa [turn_axis] using h.symm

/-- The four entries are the meridional and azimuthal speeds in the
basis (grad x, ∂φ), followed by their derivatives with respect to x. -/
structure Jet where
  p : ℝ
  h : ℝ
  dp : ℝ
  dh : ℝ

def field (p h : ℝ) (y : Space) : Space :=
  p • (axis - height y • y) + h • turn y

def Jet.velocity (J : Jet) (y : Space) := field J.p J.h y

def Jet.variation (J : Jet) (y v : Space) :=
  J.p • (-(height y • v + height v • y)) +
  (J.dp * height v) • (axis - height y • y) +
  (J.h • turn v + (J.dh * height v) • turn y)

theorem height_derivative {Y : ℝ → Space} {t : ℝ} (hy : HasDerivAt Y v t) :
    HasDerivAt (fun r => height (Y r)) (height v) t := by
  have h := (hasDerivAt_const t axis).inner ℝ hy
  rw [inner_zero_left,add_zero] at h
  exact h

theorem turn_derivative {Y : ℝ → Space} {t : ℝ} (hy : HasDerivAt Y v t) :
    HasDerivAt (fun r => turn (Y r)) (turn v) t :=
  turn.hasFDerivAt.comp_hasDerivAt t hy

theorem variation_derivative {Y : ℝ → Space} {p h : ℝ → ℝ} {t p' h' : ℝ}
    (hy : HasDerivAt Y v t)
    (hp : HasDerivAt p p' (height (Y t))) (hh : HasDerivAt h h' (height (Y t))) :
    let J : Jet := ⟨p (height (Y t)),h (height (Y t)),p',h'⟩
    HasDerivAt (fun s => field (p (height (Y s))) (h (height (Y s))) (Y s))
      (J.variation (Y t) v) t := by
  have H := height_derivative hy
  exact ((hp.comp (h := fun s => height (Y s)) t H).fun_smul ((H.fun_smul hy).const_sub axis)).add
    ((hh.comp (h := fun s => height (Y s)) t H).fun_smul (turn_derivative hy))

theorem Jet.height_velocity (J : Jet) (y : Space) :
    height (J.velocity y) = J.p * radius (height y) := by
  unfold Jet.velocity field height radius
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,horizontal,inner_sub_right,
    real_inner_self_eq_norm_sq,unit_axis,real_inner_smul_right]
  ring

theorem Jet.radial (J : Jet) (hv : Tangent y v) :
    ⟪v,J.variation y v⟫_ℝ =
    J.dp * height v ^ 2 - height y * J.p * ‖v‖^2 + J.dh * height v * ⟪turn y,v⟫_ℝ := by
  simp only [Jet.variation,inner_add_right,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_comm axis v,real_inner_comm y v,hv.orth,orthogonal,
    inner_sub_right,real_inner_comm (turn y) v]
  unfold height
  ring

theorem Jet.azimuthal (J : Jet) (hv : Tangent y v) :
    ⟪turn y,J.variation y v⟫_ℝ + ⟪turn (J.velocity y),v⟫_ℝ =
      -2 * height y * J.p * ⟪turn y,v⟫_ℝ + J.dh * height v * radius (height y) := by
  have h : ⟪turn (turn y),v⟫_ℝ = -⟪turn y,turn v⟫_ℝ := skew ..
  simp only [Jet.variation, Jet.velocity,field,map_add,map_sub,map_smul,turn_axis,
    inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    inner_sub_right,inner_sub_left,inner_neg_right,inner_zero_left,
    real_inner_comm y (turn y),orthogonal,real_inner_comm axis (turn y),horizontal,
    real_inner_self_eq_norm_sq,h,turn_norm,hv.unit,radius]
  ring

end Vacuum.Axial
