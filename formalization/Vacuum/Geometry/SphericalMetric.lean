module

public import Vacuum.Geometry.PolarBracket
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The abstract comparison geometry in actual (u,v,s,t) coordinates on
a stereographic chart. This is the comparison frame for all subsequent
Lie commutations, independent of the physical spacetime metric.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Filter Set
open scoped Topology

def radius (x : Vec) := x 1 - x 0

def factor (x : Vec) := (1+x 2 ^ 2+x 3 ^ 2)/2

def speed (x : Vec) := factor x / radius x

def region : Set Vec := {x | 0 < radius x}

def polar (x : Vec) : Polar := ⟨1/radius x,x 3/radius x,-x 2/radius x⟩

def field : Tetrad :=
  ![fun _ => axis 0,fun _ => axis 1,fun y => speed y • axis 2,fun y => speed y • axis 3]

def form (x : Vec) : Bilinear :=
  (-2:ℝ) • ((coord 0).smulRight (coord 1)+(coord 1).smulRight (coord 0)) +
    ((radius x/factor x)^2) • ((coord 2).smulRight (coord 2)+(coord 3).smulRight (coord 3))

theorem form_apply (x a b : Vec) :
    form x a b = -2*(a 0*b 1 + a 1*b 0) +
      (radius x/factor x)^2*(a 2*b 2+a 3*b 3) := by
  simp [form]
  ring

theorem factor_pos (x : Vec) : 0 < factor x := by
  unfold factor
  positivity

theorem region_open : IsOpen region := isOpen_lt continuous_const
  ((continuous_apply 1).sub (continuous_apply 0))

variable {x : Vec}

theorem radius_pos (hx : x ∈ region) : 0 < radius x := hx

theorem speed_pos (hx : x ∈ region) : 0 < speed x := div_pos (factor_pos x) hx

theorem radius_speed (hx : x ∈ region) : radius x * speed x = factor x :=
  mul_div_cancel₀ _ (radius_pos hx).ne'

theorem speed_scale (hx : x ∈ region) : radius x/factor x * speed x = 1 := by
  unfold speed
  have hh := (factor_pos x).ne'
  have hr := (radius_pos hx).ne'
  field_simp

theorem speed_regular (hx : x ∈ region) (n : WithTop ℕ∞) : ContDiffAt ℝ n speed x := by
  have hr := (radius_pos hx).ne'
  have hf : ContDiffAt ℝ n factor x := by unfold factor; fun_prop
  have he : ContDiffAt ℝ n radius x := by unfold radius; fun_prop
  exact hf.div he hr

def normalizer (b : ℝ) : Vec →ₗ[ℝ] Vec where
  toFun a := ![(a 0-a 1)/2,(a 0+a 1)/2,b*a 2,b*a 3]
  map_add' a d := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by funext i; fin_cases i <;> simp <;> ring

def standard (b : ℝ) (hb : b ≠ 0) : Vec ≃ₗ[ℝ] Vec where
  toLinearMap := normalizer b
  invFun a := ![a 1+a 0,a 1-a 0,a 2/b,a 3/b]
  left_inv a := by funext i; fin_cases i <;> simp [normalizer] <;> field_simp <;> ring
  right_inv a := by funext i; fin_cases i <;> simp [normalizer] <;> field_simp

theorem normalized (hx : x ∈ region) (a b : Vec) :
    form x (normalizer (speed x) a) (normalizer (speed x) b) = minkowski a b := by
  rw [form_apply,minkowski_apply]
  simp [normalizer,Fin.sum_univ_four,sign]
  have hs := congrArg (fun t : ℝ => t^2) (speed_scale hx)
  linear_combination (a 2*b 2 + a 3*b 3) * hs

theorem form_regular (x : Vec) (n : WithTop ℕ∞) : ContDiffAt ℝ n form x := by
  have hs : ContDiffAt ℝ n (fun y => (radius y/factor y)^2) x := by
    have hr : ContDiffAt ℝ n radius x := by unfold radius; fun_prop
    have hf : ContDiffAt ℝ n factor x := by unfold factor; fun_prop
    exact (hr.div hf (factor_pos x).ne').pow 2
  apply Lorentz.regular_by_eval
  intro a
  apply Lorentz.regular_by_eval
  intro b
  simp only [form_apply]
  exact contDiffAt_const.add (hs.mul contDiffAt_const)

def spacetime : Lorentz where
  domain := region
  isOpen := region_open
  g := form
  regular x _ := form_regular x 2
  tetrad _ hx := ⟨(standard _ (speed_pos hx).ne').toContinuousLinearEquiv,normalized hx⟩

theorem gram (hx : x ∈ region) :
    spacetime.gram x (screenVectors field x) = 1 := by
  have he : (radius x/factor x)^2*(speed x*speed x) = 1 := by
    rw [← sq,← mul_pow,speed_scale hx,one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lorentz.gram,spacetime,screenVectors,field,form_apply] <;> linear_combination he

theorem nullAt (hx : x ∈ region) : NullAt spacetime field x := by
  have hne : axis 0 ≠ 0 := fun h => by simpa using congrFun h 0
  refine ⟨⟨hx,hne,?_,?_,?_⟩,⟨?_,?_,?_⟩,gram hx⟩
  · simp [spacetime,form_apply,field]
  · intro i; fin_cases i <;> simp [spacetime,form_apply,field,screenVectors]
  · rw [gram hx,Matrix.det_one]; exact one_ne_zero
  · simp [spacetime,form_apply,field]
  · simp [spacetime,form_apply,field]
  · intro i; fin_cases i <;> simp [spacetime,form_apply,field,screenVectors]

theorem field_regular (hx : x ∈ region) (n : WithTop ℕ∞) (i : Slot) :
    ContDiffAt ℝ n (field i) x := by
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (speed_regular hx n).fun_smul contDiffAt_const
  · exact (speed_regular hx n).fun_smul contDiffAt_const

theorem frame (hx : x ∈ region) : FrameTwo spacetime field x :=
  ⟨⟨(region_open.eventually_mem hx).mono (fun _ h => nullAt h),
    fun i => (field_regular hx 2 i).differentiableAt (by norm_num)⟩,field_regular hx 2⟩

end Vacuum.Geometry.Spin.Spherical
