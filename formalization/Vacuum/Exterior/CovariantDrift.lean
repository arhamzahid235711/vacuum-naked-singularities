module

public import Vacuum.Exterior.LabelChange

/-!
Lie derivative and signed tensor generator on an angular overlap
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

variable {φ : One} {x : Label} {A B : Front}

theorem deriv_mul {f g : Two} (v : Label) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    D v (fun y => f y * g y) x = D v f x * g x + f x * D v g x := by
  let L := ContinuousLinearMap.mul ℝ Screen
  change D v (fun y => (L ∘ f) y (g y)) x = _
  rw [D_apply v (L.differentiableAt.comp x hf) hg]
  change D v (L ∘ f) x (g x) + _ = _
  rw [D_comp v L.differentiableAt hf, D, L.fderiv]
  rfl

theorem deriv_trans {f : Two} (v : Label) (hf : DifferentiableAt ℝ f x) :
    D v (fun y => (f y).transpose) x = (D v f x).transpose := by
  change D v (Sheet.transpose ∘ f) x = _
  rw [D_comp v Sheet.transpose.differentiableAt hf, D, Sheet.transpose.fderiv]
  rfl

/-- The velocity transforms contravariantly and the metric by pullback.
All identities are local to a neighbourhood of the point under consideration. -/
structure Patch (φ : One) (A B : Front) (x : Label) : Prop where
  smooth : ContDiffAt ℝ 2 φ x
  g : ∀ᶠ y in 𝓝 x, A.g y = congruence (jac φ y) (B.g (φ y))
  b : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y (A.b y) = B.b (φ y)
  dg : DifferentiableAt ℝ A.g x
  dg' : DifferentiableAt ℝ B.g (φ x)
  db : DifferentiableAt ℝ A.b x
  db' : DifferentiableAt ℝ B.b (φ x)

theorem Patch.lie_eq (h : Patch φ A B x) :
    lie A.b A.g x = congruence (jac φ x) (lie B.b B.g (φ x)) := by
  have hf := h.smooth.differentiableAt (by simp)
  have hk := (jac_smooth (n := 1) h.smooth).differentiableAt (by simp)
  have hd := h.dg'.comp x hf
  have ht : DifferentiableAt ℝ (fun y => (jac φ y).transpose) x :=
    Sheet.transpose.differentiableAt.comp x hk
  have hb : D (A.b x) φ x = B.b (φ x) := h.b.self_of_nhds
  have hg : A.g =ᶠ[𝓝 x] fun y => jac φ y * (B.g ∘ φ) y * (jac φ y).transpose := h.g
  have hm := moving h.smooth h.db h.db' h.b
  have hprod : DifferentiableAt ℝ (fun y => jac φ y * (B.g ∘ φ) y) x := hk.mul hd
  rw [lie_formula A.b h.dg, lie_formula B.b h.dg', D_congr hg, deriv_mul _ hprod ht,
    deriv_mul _ hk hd, deriv_trans _ hk, D_comp _ h.dg' hf, hb, hg.self_of_nhds, congruence_apply]
  simp only [Function.comp_apply, mul_add, add_mul, mul_assoc]
  have hm' := congrArg Matrix.transpose hm
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul] at hm'
  rw [← mul_assoc (jac φ x) (jac B.b _), ← hm, ← hm']
  simp only [mul_add,add_mul,mul_assoc]
  abel


variable (hA : ∀ y, (A.g y).PosDef) (hB : ∀ y, (B.g y).PosDef)
include hA in
theorem lie_trace (hd : DifferentiableAt ℝ A.g x) :
    ((A.g x)⁻¹ * lie A.b A.g x).trace = 2 * A.δ x := by
  have hs := A.shear_trace hA hd
  rw [S, deformation, mul_sub, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA x).det_pos.ne'),
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hs
  simpa [δ,mul_comm] using (sub_eq_zero.mp hs)

include hA hB

theorem Patch.dual (h : Patch φ A B x) :
    (jac φ x).transpose * (A.g x)⁻¹ * jac φ x = (B.g (φ x))⁻¹ := by
  have he : jac φ x * B.g (φ x) * (jac φ x).transpose = (1:ℝ) • A.g x := by
    rw [one_smul]
    exact h.g.self_of_nhds.symm
  exact (dual_metric (hA x) (hB _) one_pos he).trans (one_smul _ _)

theorem Patch.div_eq (h : Patch φ A B x) : A.δ x = B.δ (φ x) := by
  have he : jac φ x * B.g (φ x) * (jac φ x).transpose = (1:ℝ) • A.g x := by
    rw [one_smul]
    exact h.g.self_of_nhds.symm
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [← lie_trace hA h.dg, ← lie_trace hB h.dg', h.lie_eq, congruence_apply,
    trace_action _ (hA x) (hB _) one_pos he, one_mul]

theorem Patch.strain (h : Patch φ A B x) :
    A.S x = congruence (jac φ x) (B.S (φ x)) := by
  change lie A.b A.g x - A.δ x • A.g x = congruence _
    (lie B.b B.g (φ x) - B.δ (φ x) • B.g (φ x))
  rw [map_sub,map_smul,h.lie_eq,h.div_eq hA hB,h.g.self_of_nhds]

theorem Patch.spin_eq (h : Patch φ A B x) (κ : ℝ) :
    A.spin κ x * jac φ x + D (A.b x) (jac φ) x = jac φ x * B.spin κ (φ x) := by
  have hm := moving h.smooth h.db h.db' h.b
  have he : A.S x * (A.g x)⁻¹ * jac φ x = jac φ x * (B.S (φ x) * (B.g (φ x))⁻¹) := by
    rw [h.strain hA hB,congruence_apply,← h.dual hA hB]
    simp only [mul_assoc]
  rw [spin,spin,sub_mul,sub_mul,Matrix.smul_mul,he,Matrix.smul_mul,one_mul,
    mul_sub,mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,h.div_eq hA hB,← hm]
  abel

end Change
end Vacuum.Exterior
