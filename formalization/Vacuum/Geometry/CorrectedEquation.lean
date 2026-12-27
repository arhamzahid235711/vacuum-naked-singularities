module

public import Vacuum.Geometry.OperatorRegular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The unlifted physical equation in the form needed for commutation.
The exceptional source ΠNP has been removed from the algebraic
discrepancy. All entries in the residual source are explicit products.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Shell

def physicalRows (E : Tetrad) (Y : Vec → Pack) (P : Scalar) (x : Vec) : Lie.Rows :=
  (fun i => principalL E (left Y i) (right Y P i) x,
   fun i => principalN E (left Y i) (right Y P i) x)

def modelRows (x : Vec) (Y : Pack) (P : ℂ) : Lie.Rows :=
  (fun i => (polar x).Lrow i (Y i.castSucc) (secondSlot Y P i),
   fun i => (polar x).Nrow i (Y i.castSucc) (secondSlot Y P i))

def rowDifference (E : Tetrad) (Y : Vec → Pack) (P : Scalar) (x : Vec) : Lie.Rows :=
  physicalRows E Y P x - modelRows x (Y x) (P x)

def inserted (E : Tetrad) (P : Scalar) (x : Vec) : Lie.Rows :=
  (![0,mD E x P,0,0],![0,3*(polar x).ρ*(P x:ℂ),0,0])

def source (M : Lorentz) (E : Tetrad) (x : Vec) : Lie.Rows :=
  let d := deviations M E x (polar x)
  let Y := W M E x
  let P := correction M E x
  (d.L Y 0,d.N Y P (cubic M E x) - ![0,3*(polar x).ρ*(P:ℂ),0,0])

variable {M : Lorentz} {E : Tetrad} {Y : Vec → Pack} {P : Scalar} {x : Vec}

theorem corrected_split (he : E 0 x = axis 0) (hy : DifferentiableAt ℝ Y x)
    (hp : DifferentiableAt ℝ P x) :
    rowDifference E Y P x =
      Lie.principalPart E Y x - Lie.model (polar x) (Y x) -
        Repair.exceptional P x + inserted E P x := by
  have hd (i : Fin 5) := differentiableAt_pi.mp hy i
  have hl (i : Slot) : left Y i = fun y => Y y i.castSucc := rfl
  have hr (i : Slot) : right Y P i = fun y => Y y i.succ - if i=1 then P y else 0 := rfl
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp only [rowDifference,physicalRows,modelRows,inserted,Lie.principalPart,
      Lie.symbol,alongL,alongN,Lie.rawJet,Lie.model,Repair.exceptional,Repair.insertion_apply,
      normal,principalL,principalN,mD,barMD,hl,hr,secondSlot,Pi.add_apply,Pi.sub_apply,
      Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,he,Lie.D_pi _ hy] <;>
    simp [Polar.Lrow,Polar.Nrow,D_sub _ (hd _) hp] <;> ring

theorem vacuum_rows (h : OpticalAt M E x) (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 M.g x) :
    rowDifference E (W M E) (correction M E) x =
      source M E x + inserted E (correction M E) x := by
  apply Prod.ext <;> funext i
  · change principalL E _ _ x - _ = _
    rw [(h.physical_pairs hv h₃ i).1]
    simp only [modelRows,L_deviation]
    fin_cases i <;> simp [source,inserted,Deviations.L]
  · change principalN E _ _ x - _ = _
    rw [(h.physical_pairs hv h₃ i).2]
    simp only [modelRows,N_deviation h]
    simp only [source,inserted,Prod.snd_add,Pi.add_apply,Pi.sub_apply,sub_add_cancel]

theorem source_eq (hx : x ∈ patch) (h : OpticalAt M E x) (he : E 0 x = axis 0)
    (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 M.g x) :
    source M E x =
      Lie.algebraic M E x (W M E x) - Lie.algebraic spacetime field x (W M E x) -
      Repair.exceptional (correction M E) x := by
  have hw : DifferentiableAt ℝ (W M E) x := differentiableAt_pi.mpr (h.W_diff h₃)
  have ht := vacuum_rows h hv h₃
  have hu := Lie.vacuum_operator h.toFrameAt hv h₃
  rw [Lie.split] at hu
  rw [corrected_split he hw h.correction_diff,sub_eq_zero.mp hu] at ht
  rw [Lie.polar_algebraic (model hx.1)]
  exact (add_right_cancel ht).symm

theorem forcing_identity (E : Tetrad) (Y : Vec → Pack) (P : Scalar) (x : Vec) :
    forcing (x 0/x 1) (x 1) (polar x) (Y x) (P x)
      (physicalRows E Y P x).1 (physicalRows E Y P x).2 =
      x 1^2 * rowEnergy (x 0/x 1) (rowDifference E Y P x) := by
  rw [forcing,rowEnergy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowSquare,rowDifference,modelRows,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc
