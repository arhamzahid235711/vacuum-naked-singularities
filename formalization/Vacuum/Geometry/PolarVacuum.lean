module

public import Vacuum.Geometry.SphericalCartan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The reference spherical chart solves the full source-free Einstein
equations. The proof uses its measured connection and curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Filter
open scoped Topology

def angularMap (x : Vec) (i j : Slot) : Vec →ₗ[ℝ] ℝ where
  toFun a := angularForm a i j x
  map_add' := by
    intro a b
    fin_cases i <;> fin_cases j <;>
      simp [angularForm,angularNumerator,Coefficients.matrix,turn] <;> ring
  map_smul' := by
    intro r a
    fin_cases i <;> fin_cases j <;>
      simp [angularForm,angularNumerator,Coefficients.matrix,turn] <;> ring

variable {x : Vec}

theorem angular_frame (hx : x ∈ region) (i j k : Slot) :
    (coeff spacetime field x (field k x)).matrix i j = angularForm (field k x) i j x := by
  have hm := model hx
  have hf := (factor_pos x).ne'
  have he : coeff spacetime field x (field 0 x) = ⟨0,0,0,0,0,0⟩ := by
    simp [coeff,hm.parallel.connection_zero]
  fin_cases k
  · change (coeff spacetime field x (field 0 x)).matrix _ _ = angularForm (field 0 x) _ _ _
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [field,angularForm,angularNumerator,Coefficients.matrix,turn]
  · change (coeff spacetime field x (field 1 x)).matrix _ _ = angularForm (field 1 x) _ _ _
    rw [hm.alongL]
    fin_cases i <;> fin_cases j <;> simp [field,angularForm,angularNumerator,Coefficients.matrix,turn]
  · change (coeff spacetime field x (field 2 x)).matrix _ _ = angularForm (field 2 x) _ _ _
    rw [hm.first]
    fin_cases i <;> fin_cases j <;>
      simp [polar,field,angularForm,angularNumerator,Coefficients.matrix,turn,speed] <;> field_simp
  · change (coeff spacetime field x (field 3 x)).matrix _ _ = angularForm (field 3 x) _ _ _
    rw [hm.second]
    fin_cases i <;> fin_cases j <;>
      simp [polar,field,angularForm,angularNumerator,Coefficients.matrix,turn,speed] <;> field_simp

theorem angular_cov (hx : x ∈ region) (a : Vec) (i : Slot) :
    spacetime.cov id a (field i) x = ∑ j, angularForm a i j x • field j x := by
  let L := spacetime.nabla (field i) x
  have hl (k : Slot) :
      L (field k x) = ∑ j, angularMap x i j (field k x) • field j x := by
    change spacetime.cov id _ _ _ = _
    rw [(frame hx).expand_cov]
    exact Finset.sum_congr rfl fun j _ => congrArg (· • field j x) (angular_frame hx i j k)
  change L a = ∑ j, angularMap x i j a • field j x
  rw [(nullAt hx).expand a]
  simp only [map_add,map_smul,hl,Finset.smul_sum,add_smul,smul_smul,smul_eq_mul,Finset.sum_add_distrib]

theorem physical_connection (hx : x ∈ region) :
    ConnectionAt spacetime field angularForm x :=
  ⟨frame hx,fun b i j => angularForm_diff b i j x,
    (region_open.eventually_mem hx).mono fun _ hy => angular_cov hy⟩

theorem flat_curvature (hx : x ∈ region) (a b c : Vec) : spacetime.R x a b c = 0 :=
  (physical_connection hx).flat (angular_flat x) a b c

theorem vacuum : spacetime.IsVacuum := by
  intro x hx b c
  simp [Lorentz.ric,flat_curvature hx]

end Vacuum.Geometry.Spin.Spherical
