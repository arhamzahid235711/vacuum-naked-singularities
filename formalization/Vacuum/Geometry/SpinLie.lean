module

public import Vacuum.Geometry.SpinAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Infinitesimal actions on the real null frame, on the five measured
curvature components, and on the two rows of the first-order equations.
The primed slot in the equation is ordered (q̄, −p̄).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Complex
open scoped ComplexConjugate

abbrev Mat := Slot → Slot → ℝ
abbrev Jet := Slot → Pack
abbrev Quad := Slot → ℂ
abbrev Rows := Quad × Quad

/-- Projection from a real frame matrix, in row convention. -/
def project (A : Mat) : Coefficients := ⟨A 0 0,A 0 2,A 0 3,A 1 2,A 1 3,A 2 3⟩

def cross (A B : Mat) : Mat := fun i j =>
  (∑ k, A i k * B k j) - ∑ k, B i k * A k j

def action (A : Mat) (Y : Pack) : Pack :=
  term (project A).A (project A).B (project A).C Y

def higher (Q : Quad) : Quad := ![Q 1,Q 2,Q 3,0]
def lower (Q : Quad) : Quad := ![0,Q 0,Q 1,Q 2]

def cubic (c : Coefficients) (Q : Quad) (i : Slot) :=
  (3 - 2 * (i.val:ℂ)) * c.A * Q i + (3 - (i.val:ℂ)) * c.B * higher Q i +
    (i.val:ℂ) * c.C * lower Q i

def primed (A : Mat) (R : Rows) : Rows :=
  let c := project A
  (fun i => cubic c R.1 i - conj c.A * R.1 i - conj c.C * R.2 i,
   fun i => cubic c R.2 i + conj c.A * R.2 i - conj c.B * R.1 i)

def symbol (T : Jet) : Rows := (alongL T,alongN T)

def indexAction (A : Mat) (T : Jet) (i : Slot) : Pack := ∑ j, A i j • T j

def jetAction (A : Mat) (T : Jet) (i : Slot) : Pack := indexAction A T i + action A (T i)

def Skew (A : Mat) : Prop := (project A).matrix = A

theorem skew_matrix (c : Coefficients) : Skew c.matrix := by
  unfold Skew
  simp [project,Coefficients.matrix]

theorem action_matrix (c : Coefficients) (Y : Pack) :
    action c.matrix Y = term c.A c.B c.C Y := by
  simp [action,project,Coefficients.matrix]

theorem Skew.cross {A B : Mat} (ha : Skew A) (hb : Skew B) :
    Skew (cross A B) := by
  rw [← ha,← hb]
  unfold Skew
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Lie.cross,project,Coefficients.matrix,
    Fin.sum_univ_four] <;> ring

theorem symbol_add (S T : Jet) : symbol (S+T) = symbol S + symbol T := by
  apply Prod.ext <;> funext i <;> simp [symbol,alongL,alongN] <;> ring

theorem symbol_sub (S T : Jet) : symbol (S-T) = symbol S - symbol T := by
  apply Prod.ext <;> funext i <;> simp [symbol,alongL,alongN] <;> ring

theorem symbol_smul (r : ℝ) (T : Jet) : symbol (r • T) = r • symbol T := by
  apply Prod.ext <;> funext i <;> simp [symbol,alongL,alongN,real_smul] <;> ring

theorem action_add (A B : Mat) (Y : Pack) :
    action (A+B) Y = action A Y + action B Y := by
  funext i
  apply Complex.ext <;>
    simp [action,term,project,Coefficients.A,Coefficients.B,Coefficients.C] <;> ring

theorem action_smul (r : ℝ) (A : Mat) (Y : Pack) :
    action (r • A) Y = r • action A Y := by
  funext i
  apply Complex.ext <;>
    simp [action,term,project,Coefficients.A,Coefficients.B,Coefficients.C] <;> ring

theorem action_sum {ι : Type*} (s : Finset ι) (A : ι → Mat) (Y : Pack) :
    action (∑ i ∈ s, A i) Y = ∑ i ∈ s, action (A i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext i
    apply Complex.ext <;> simp [action,project,term,Coefficients.A,Coefficients.B,Coefficients.C]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,action_add,ih]

theorem action_right (A : Mat) (X Y : Pack) :
    action A (X+Y) = action A X + action A Y := by
  funext i
  fin_cases i <;> simp [action,term,next,prev] <;> ring

theorem action_neg (A : Mat) (X : Pack) : action A (-X) = -action A X := by
  funext i
  fin_cases i <;> simp [action,term,next,prev] <;> ring

theorem action_sub (A : Mat) (X Y : Pack) :
    action A (X-Y) = action A X - action A Y := by
  rw [sub_eq_add_neg,action_right,action_neg,sub_eq_add_neg]

end Vacuum.Geometry.Spin.Lie
