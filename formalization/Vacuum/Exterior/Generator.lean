module

public import Vacuum.Exterior.Propagator
public import Vacuum.Exterior.FrozenRay
import Mathlib.Tactic.Module

/-!
# The tensor generator in the original angular coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

def jac (b : One) (y : Label) : Screen := fun i j => dv b i j y

theorem advect (b : One) (H : Two) (y : Label) (hH : DifferentiableAt ℝ H y) (i j : Idx) :
    (D (b y) H y) i j = ∑ k, b y k * dm H k i j y := by
  have he : ∀ k, (D (e k) H y) i j = dm H k i j y := by
    intro k
    exact (congrArg (fun L : Label →L[ℝ] ℝ => L (e k))
      (((Sheet.entry i j).hasFDerivAt.comp y hH.hasFDerivAt).fderiv)).symm
  have hb : b y = ∑ i, b y i • e i := by
    ext i
    fin_cases i <;> simp [e,FlatCone.basis,Pi.single_apply]
  calc
    _ = (D (∑ k, b y k • e k) H y) i j := by rw [← hb]
    _ = _ := by
      simp only [D,dm,d] at he ⊢
      simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,he]

theorem lie_formula (b : One) {H : Two} {y : Label} (hH : DifferentiableAt ℝ H y) :
    lie b H y = D (b y) H y + jac b y * H y + H y * (jac b y).transpose := by
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,advect b H y hH]
  simp only [lie,Matrix.mul_apply,jac,Matrix.transpose_apply,Fin.sum_univ_two]
  ring

variable (A : Front)
def σ (κ : ℝ) (y : Label) := A.δ y / 2 - 2*κ
def spin (κ : ℝ) (y : Label) :=
  jac A.b y - (1/2:ℝ) • (A.S y * (A.g y)⁻¹) -
    (A.δ y / 4 + κ) • (1:Screen)

def slots (m : Screen) : End Screen :=
  ContinuousLinearMap.mul ℝ Screen m + (ContinuousLinearMap.mul ℝ Screen).flip m.transpose

theorem slots_val (m G : Screen) : slots m G = m * G + G * m.transpose := rfl

def operator (κ : ℝ) (y : Label) := slots (A.spin κ y)
abbrev Push (κ : ℝ) := Travel A.b (A.operator κ)

theorem generator_eq {H : Two} {y : Label} (hH : DifferentiableAt ℝ H y)
    (hs : (H y).transpose = H y) (κ : ℝ) :
    Travel.generator A.b (A.operator κ) H y = A.transport H κ y := by
  rw [Travel.generator,operator,slots_val,transport,lie_formula A.b hH]
  change A.spin κ y * H y + H y * (A.spin κ y).transpose + D (A.b y) H y = _
  simp only [spin,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,
    sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,sym,Matrix.transpose_mul,
    hs, mul_assoc]
  module


theorem lie_sym {y : Label} (hg : ∀ x, (A.g x).transpose = A.g x) :
    (lie A.b A.g y).transpose = lie A.b A.g y := by
  ext i j
  have he (l : Idx) : dm A.g l i j y = dm A.g l j i y := by
    have hh : (fun z => A.g z i j) = fun z => A.g z j i :=
      funext fun z => congrArg (fun G : Screen => G j i) (hg z)
    unfold dm
    rw [hh]
  have hh (i j : Idx) : A.g y i j = A.g y j i :=
    congrArg (fun G : Screen => G j i) (hg y)
  simp only [Matrix.transpose_apply,lie]
  apply Finset.sum_congr rfl
  intro k _
  rw [he,hh k j,hh i k]
  ring

theorem metric_generator (κ : ℝ) (hg : ∀ y, (A.g y).PosDef)
    {y : Label} (hd : DifferentiableAt ℝ A.g y) :
    Travel.generator A.b (A.operator κ) A.g y = A.σ κ y • A.g y := by
  have hs (y : Label) := Sheet.trans _ (hg y)
  have hS : (A.S y).transpose = A.S y := by
    rw [S,deformation,Matrix.transpose_sub,Matrix.transpose_smul,A.lie_sym hs,hs]
  rw [A.generator_eq hd (hs y), transport, mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (hg y).det_pos.ne'),mul_one,sym,hS,S,deformation,σ,δ]
  module


def tensorMap : Screen →L[ℝ] End Screen :=
  ContinuousLinearMap.mul ℝ Screen +
    (ContinuousLinearMap.mul ℝ Screen).flip.comp Sheet.transpose

theorem tensorMap_apply (m : Screen) : tensorMap m = slots m := rfl

theorem regular_operator {κ : ℝ} {n : ℕ} (hr : ContDiff ℝ n (A.spin κ)) :
    ContDiff ℝ n (A.operator κ) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Screen) (F := End Screen) tensorMap).comp hr

end Front
end Vacuum.Exterior
