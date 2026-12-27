module

public import Vacuum.Exterior.Intertwine
public import Vacuum.Geometry.OperatorCalculus

/-!
The symmetric torsion derivative as an intrinsic metric variation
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
variable {x : Label} {g : Two} {η : One}

/-- The vector field metrically dual to the torsion one-form. -/
def raised (g : Two) (η : One) : One := fun y => (g y)⁻¹ *ᵥ η y

theorem lower (hg : (g x).PosDef) (η : One) :
    g x *ᵥ raised g η x = η x := by
  rw [raised,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Matrix.one_mulVec]

theorem raised_diff (hg : (g x).PosDef)
    (hd : DifferentiableAt ℝ g x) (he : DifferentiableAt ℝ η x) :
    DifferentiableAt ℝ (raised g η) x := by
  have d (i j : Idx) : DifferentiableAt ℝ (fun y => g y i j) x :=
    (Sheet.entry i j).differentiableAt.comp x hd
  have det : DifferentiableAt ℝ (fun y => (g y).det) x := by
    simp only [Matrix.det_fin_two]
    exact ((d 0 0).mul (d 1 1)).sub ((d 0 1).mul (d 1 0))
  have adj (i j : Idx) : DifferentiableAt ℝ (fun y => (g y).adjugate i j) x := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact d 1 1
    · exact (d 0 1).neg
    · exact (d 1 0).neg
    · exact d 0 0
  have di (i j : Idx) : DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
    exact (det.inv hg.det_pos.ne').mul (adj i j)
  rw [differentiableAt_pi]
  intro i
  change DifferentiableAt ℝ (fun y => ∑ j, (g y)⁻¹ i j * η y j) x
  exact DifferentiableAt.fun_sum (fun j _ => (di i j).fun_mul (differentiableAt_pi.mp he j))

theorem diff_lower (hg : ∀ y, (g y).PosDef) (hd : DifferentiableAt ℝ g x)
    (he : DifferentiableAt ℝ η x) (i j : Idx) :
    dv η i j x = ∑ l, (dm g i j l x * raised g η x l + g x j l * dv (raised g η) i l x) := by
  let u := raised g η
  have du := raised_diff (hg x) hd he
  have d (l : Idx) : DifferentiableAt ℝ (fun y => g y j l) x :=
    (Sheet.entry _ _).differentiableAt.comp x hd
  have h : (fun y => η y j) = (fun y => ∑ l, g y j l * u y l) :=
    funext fun y => congrFun (lower (hg y) η).symm j
  unfold dv dm Angular.d
  rw [h, D_sum _ (F := fun l y => g y j l * u y l)
    (fun l _ => (d l).fun_mul (differentiableAt_pi.mp du l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (D_smul (e i) (d l) (differentiableAt_pi.mp du l)).trans (add_comm _ _)

theorem contracted_Γ (hg : (g x).PosDef) (η : One) (i j : Idx) :
    (∑ k, Γ g k i j x * η x k) =
      ∑ l, raised g η x l * (dm g i j l x + dm g j i l x - dm g l i j x) / 2 := by
  have ht (k l : Idx) : (g x)⁻¹ k l = (g x)⁻¹ l k :=
    congrArg (fun H : Screen => H l k) (Sheet.trans _ hg.inv)
  simp only [Γ,raised,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [ht 1 0]
  ring

theorem torsion_lie (hg : ∀ y, (g y).PosDef) (hd : DifferentiableAt ℝ g x)
    (he : DifferentiableAt ℝ η x) :
    cov g η x + (cov g η x).transpose = lie (raised g η) g x := by
  have hs (i j : Idx) (y : Label) : g y i j = g y j i :=
    congrArg (fun H : Screen => H j i) (Sheet.trans _ (hg y))
  ext i j
  have hh (l : Idx) : dm g l j i x = dm g l i j x := by
    unfold dm
    rw [show (fun y => g y j i) = fun y => g y i j from funext (hs j i)]
  simp only [Matrix.add_apply,Matrix.transpose_apply,cov,diff_lower hg hd he,contracted_Γ (hg x),
    lie,Fin.sum_univ_two,hh]
  rw [hs j 0, hs j 1]
  ring

end Change
end Vacuum.Exterior
