module

public import Vacuum.Exterior.StationaryShear

/-!
Jacobian transport for a change of the marked angular coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Change
open Vacuum.Exterior.Angular Front Forward

/-- Row i records the image of the i-th coordinate vector. Thus
composition is represented by multiplication in the reversed order. -/
def mat : (Label →L[ℝ] Label) →L[ℝ] Screen :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j => A (e i) j
      map_add' := by intro A B; rfl
      map_smul' := by intro t A; rfl }

theorem mat_apply (A : Label →L[ℝ] Label) (i j : Idx) : mat A i j = A (e i) j := rfl

theorem expand (x : Label) : x = ∑ i, x i • e i := by
  ext i
  fin_cases i <;> simp [e,FlatCone.basis,Pi.single_apply]

theorem mat_comp (A B : Label →L[ℝ] Label) : mat (A.comp B) = mat B * mat A := by
  ext i j
  rw [mat_apply,ContinuousLinearMap.comp_apply,expand (B _),map_sum,Finset.sum_apply,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul];rfl

variable {φ b b' : One} {x : Label}

theorem jac_eq (hf : DifferentiableAt ℝ φ x) : jac φ x = mat (fderiv ℝ φ x) := by
  ext i j
  have h := ((ContinuousLinearMap.proj j : Label →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h (e i)

theorem jac_near (hf : ContDiffAt ℝ 2 φ x) :
    jac φ =ᶠ[𝓝 x] mat ∘ fderiv ℝ φ := by
  filter_upwards [hf.eventually (by simp)] with y hy
  exact jac_eq (hy.differentiableAt (by simp))

theorem jac_smooth {n : ℕ} (hf : ContDiffAt ℝ (n+1:ℕ) φ x) : ContDiffAt ℝ n (jac φ) x := by
  have h : ContDiffAt ℝ n (fderiv ℝ φ) x := hf.fderiv_right (by simp)
  apply (mat.contDiff.contDiffAt.comp x h).congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with y hy
  exact jac_eq (hy.differentiableAt (by simp))

theorem jac_deriv (hf : ContDiffAt ℝ 2 φ x) (v : Label) :
    D v (jac φ) x = mat (fderiv ℝ (fderiv ℝ φ) x v) := by
  rw [D_congr (jac_near hf)]
  have hh := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  exact DFunLike.congr_fun (mat.hasFDerivAt.comp x hh.hasFDerivAt).fderiv v


/-- The derivative of the coordinate transition along the drift accounts
for the entire inhomogeneous term in the transformation of its Jacobian. -/
theorem moving (hf : ContDiffAt ℝ 2 φ x) (hb : DifferentiableAt ℝ b x)
    (hb' : DifferentiableAt ℝ b' (φ x))
    (h : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y (b y)=b' (φ y)) :
    jac b x * jac φ x + D (b x) (jac φ) x = jac φ x * jac b' (φ x) := by
  have df := hf.differentiableAt (by simp)
  have dd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [jac_eq df, jac_eq hb, jac_eq hb', ← mat_comp, ← mat_comp, jac_deriv hf, ← map_add]
  congr 1
  ext1 v
  have hd : D v (fun y => fderiv ℝ φ y (b y)) x = D v (b' ∘ φ) x := D_congr h v
  rw [D_apply v dd hb, D_comp v hb' df, add_comm] at hd
  change fderiv ℝ φ x (D v b x) + fderiv ℝ (fderiv ℝ φ) x (b x) v = D (D v φ x) b' (φ x)
  rw [hf.isSymmSndFDerivAt (by simp) (b x) v]
  exact hd

end Change
end Vacuum.Exterior
