module

public import Vacuum.Geometry.ShellVacuum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The order-zero positive-side comparison of UE-004. The two metrics may
differ on the same coordinates. Subtract the corrected physical Bianchi
pairs, retaining the first frame in the principal part. No derivative
along L of the correction is taken.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

def gap (d e : Deviations) : Deviations :=
  ⟨d.AL-e.AL,d.BL-e.BL,d.CL-e.CL,d.Am-e.Am,d.Bm-e.Bm,d.Cm-e.Cm,
    d.Abar-e.Abar,d.Bbar-e.Bbar,d.Cbar-e.Cbar⟩

theorem gap_L (d e : Deviations) (Y Z : Pack) (a b c : ℂ) (i : Slot) :
    d.L Y a i - e.L Z b i - (if i = 1 then c else 0) =
      d.L (Y-Z) (a-b-c) i + (gap d e).L Z 0 i := by
  fin_cases i <;> simp [gap,Deviations.L] <;> ring

theorem gap_N (d e : Deviations) (Y Z : Pack) (P Q T S : ℂ) (i : Slot) :
    d.N Y P T i - e.N Z Q S i =
      d.N (Y-Z) (P-Q) (T-S) i + (gap d e).N Z Q 0 i := by
  fin_cases i <;> simp [gap,Deviations.N] <;> ring

theorem second_sub (Y Z : Pack) (P Q : ℂ) (i : Slot) :
    secondSlot (Y-Z) (P-Q) i = secondSlot Y P i - secondSlot Z Q i := by
  by_cases hi : i = 1 <;> simp [secondSlot,hi]
  ring

theorem Lrow_sub (U : Polar) (i : Slot) (a b c d : ℂ) :
    U.Lrow i (a-c) (b-d) = U.Lrow i a b - U.Lrow i c d := by
  simp only [Polar.Lrow]
  ring

theorem Nrow_sub (U : Polar) (i : Slot) (a b c d : ℂ) :
    U.Nrow i (a-c) (b-d) = U.Nrow i a b - U.Nrow i c d := by
  simp only [Polar.Nrow]
  ring

def advL (G : Tetrad) (Z : Vec → Pack) (x : Vec) (i : Slot) :=
  D (G 1 x) (left Z i) x - mD G x (fun y => Z y i.succ)

def advN (G : Tetrad) (Z : Vec → Pack) (x : Vec) (i : Slot) :=
  -barMD G x (left Z i)

variable {Y Z : Vec → Pack} {P Q : Vec → ℂ} {E F : Tetrad} {x : Vec}

theorem m_gap (E F : Tetrad) (f : Vec → ℂ) (x : Vec) :
    mD (E-F) x f = mD E x f - mD F x f := by
  simp only [mD,Pi.sub_apply,D,map_sub]
  ring

theorem bar_gap (E F : Tetrad) (f : Vec → ℂ) (x : Vec) :
    barMD (E-F) x f = barMD E x f - barMD F x f := by
  simp only [barMD,Pi.sub_apply,D,map_sub]
  ring

theorem m_sub (E : Tetrad) (hf : DifferentiableAt ℝ P x)
    (hg : DifferentiableAt ℝ Q x) :
    mD E x (P-Q) = mD E x P - mD E x Q := by
  simp only [mD,show P-Q = fun y => P y - Q y by rfl,D_sub _ hf hg]
  ring

theorem bar_sub (E : Tetrad) (hf : DifferentiableAt ℝ P x)
    (hg : DifferentiableAt ℝ Q x) :
    barMD E x (P-Q) = barMD E x P - barMD E x Q := by
  simp only [barMD,show P-Q = fun y => P y - Q y by rfl,D_sub _ hf hg]
  ring

theorem right_sub (Y Z : Vec → Pack) (P Q : Vec → ℂ) (i : Slot) :
    right (Y-Z) (P-Q) i = right Y P i - right Z Q i :=
  funext fun x => second_sub (Y x) (Z x) (P x) (Q x) i

theorem principalL_sub (E : Tetrad)
    (hY : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hZ : ∀ i, DifferentiableAt ℝ (fun y => Z y i) x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) (i : Slot) :
    principalL E (left (Y-Z) i) (right (Y-Z) (P-Q) i) x =
      principalL E (left Y i) (right Y P i) x -
      principalL E (left Z i) (right Z Q i) x := by
  rw [principalL,right_sub,m_sub E (right_diff hY hP i) (right_diff hZ hQ i),
    show left (Y-Z) i = (fun y => Y y i.castSucc - Z y i.castSucc) by rfl,
    D_sub _ (hY _) (hZ _)]
  unfold principalL left
  abel

theorem principalN_sub (E : Tetrad)
    (hY : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hZ : ∀ i, DifferentiableAt ℝ (fun y => Z y i) x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) (i : Slot) :
    principalN E (left (Y-Z) i) (right (Y-Z) (P-Q) i) x =
      principalN E (left Y i) (right Y P i) x -
      principalN E (left Z i) (right Z Q i) x := by
  rw [principalN,right_sub,
    show right Y P i - right Z Q i = (fun y => right Y P i y - right Z Q i y) by rfl,
    D_sub _ (right_diff hY hP i) (right_diff hZ hQ i),
    show left (Y-Z) i = left Y i - left Z i by rfl,
    bar_sub E (P := left Y i) (Q := left Z i) (hY _) (hZ _)]
  unfold principalN
  abel

theorem principalL_gap (E F : Tetrad)
    (hZ : ∀ i, DifferentiableAt ℝ (fun y => Z y i) x)
    (hQ : DifferentiableAt ℝ Q x) (i : Slot) :
    principalL E (left Z i) (right Z Q i) x -
      principalL F (left Z i) (right Z Q i) x =
      advL (E-F) Z x i + (if i=1 then mD (E-F) x Q else 0) := by
  have hm : mD (E-F) x (right Z Q i) =
      mD (E-F) x (fun y => Z y i.succ) -
      (if i=1 then mD (E-F) x Q else 0) := by
    by_cases hi : i = 1
    · rw [show right Z Q i = (fun y => Z y i.succ) - Q by
        funext y
        simp [right,hi], ite_eq_left hi]
      exact m_sub (E-F) (hZ _) hQ
    · rw [show right Z Q i = (fun y => Z y i.succ) by
        funext y
        simp [right,hi], ite_eq_right hi, sub_zero]
  have hd : D (E 1 x) (left Z i) x - D (F 1 x) (left Z i) x =
      D ((E-F) 1 x) (left Z i) x := by simp only [D,Pi.sub_apply,map_sub]
  rw [principalL,principalL,sub_sub_sub_comm,hd,← m_gap,hm]
  unfold advL
  abel

theorem principalN_gap (h : E 0 x = F 0 x) (Z : Vec → Pack) (Q : Vec → ℂ) (i : Slot) :
    principalN E (left Z i) (right Z Q i) x -
      principalN F (left Z i) (right Z Q i) x = advN (E-F) Z x i := by
  rw [principalN,principalN,h,advN,bar_gap]
  abel

end Vacuum.Cap.Comparison
