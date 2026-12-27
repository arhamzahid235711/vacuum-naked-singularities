module

public import Vacuum.Exterior.TorsionLie

/-!
Transformation of the inhomogeneous stationary shear equation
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

open scoped Matrix

variable {φ : One} {A B : Front} {x : Label}

theorem push (hf : DifferentiableAt ℝ φ x) (v : Label) :
    fderiv ℝ φ x v = (jac φ x).transpose *ᵥ v := by
  rw [jac_eq hf]
  have h := congrArg (fderiv ℝ φ x) (expand v)
  rw [h,map_sum]
  ext i
  rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem sym_trace (hg : ∀ y, (A.g y).PosDef) (H : Screen) :
    2*((A.g x)⁻¹ * H).trace = ((A.g x)⁻¹ * (H+H.transpose)).trace := by
  have h : ((A.g x)⁻¹ * H.transpose).trace = ((A.g x)⁻¹ * H).trace := by
    rw [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv,Sheet.trans _ (hg _),Matrix.trace_mul_comm]
  rw [mul_add,Matrix.trace_add,h,two_mul]

def square (v : Label) : Screen := fun i j => v i*v j

theorem square_eq (K : Screen) (v : Label) :
    square (K *ᵥ v) + (square (K *ᵥ v)).transpose = congruence K (square v + (square v).transpose) := by
  rw [congruence_apply]
  ext i j
  simp only [Matrix.add_apply,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [square,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

variable (hA : ∀ y, (A.g y).PosDef) (hB : ∀ y, (B.g y).PosDef)
include hA hB

theorem Patch.hat_eq (h : Patch φ A B x) {U V : Screen}
    (hu : U+U.transpose = congruence (jac φ x) (V+V.transpose)) :
    hat (A.g x) U = congruence (jac φ x) (hat (B.g (φ x)) V) := by
  have he : jac φ x * B.g (φ x) * (jac φ x).transpose = (1:ℝ) • A.g x := by
    rw [one_smul]
    exact h.g.self_of_nhds.symm
  have ht : ((A.g x)⁻¹ * U).trace = ((B.g (φ x))⁻¹ * V).trace := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [sym_trace hA,sym_trace hB,hu,congruence_apply,
      trace_action _ (hA x) (hB _) one_pos he,one_mul]
  rw [hat,hat,hu,ht,map_sub,map_smul,h.g.self_of_nhds]

theorem Patch.raise_eq (h : Patch φ A B x)
    (he : A.η x = jac φ x *ᵥ B.η (φ x)) :
    fderiv ℝ φ x (raised A.g A.η x) = raised B.g B.η (φ x) := by
  rw [push (h.smooth.differentiableAt (by simp)),raised,he,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h.dual hA hB]
  rfl

/-- No compatibility hypothesis on the stationary tensor is used. -/
theorem source_eq (h : ∀ᶠ y in 𝓝 x, Patch φ A B y)
    (he : ∀ᶠ y in 𝓝 x, A.η y = jac φ y *ᵥ B.η (φ y))
    (hd : DifferentiableAt ℝ A.η x) (hd' : DifferentiableAt ℝ B.η (φ x))
    (hc : A.C x = B.C (φ x)) :
    A.shearSource x = congruence (jac φ x) (B.shearSource (φ x)) := by
  have a := h.self_of_nhds
  have hp : Patch φ {A with b := raised A.g A.η} {B with b := raised B.g B.η} x :=
    ⟨a.smooth,a.g,(h.and he).mono (fun _ h' => h'.1.raise_eq hA hB h'.2),a.dg,a.dg',
      raised_diff (hA _) a.dg hd, raised_diff (hB _) a.dg' hd'⟩
  rw [shearSource,shearSource,map_sub,map_add,map_smul,a.strain hA hB,hc]
  congr 2
  · apply a.hat_eq hA hB
    rw [torsion_lie hA a.dg hd,torsion_lie hB a.dg' hd']
    exact hp.lie_eq
  apply a.hat_eq hA hB
  rw [he.self_of_nhds]
  exact square_eq _ _

end Change
end Vacuum.Exterior
