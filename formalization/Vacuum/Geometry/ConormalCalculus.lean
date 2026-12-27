module

public import Vacuum.Geometry.SphericalSpan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Scalar conormal calculus on the comparison chart. The variables agree
with MS-2c. No bounds on reciprocal u are used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Complex
open scoped Topology ContDiff ComplexConjugate

abbrev Scalar := Vec → ℂ

def patch : Set Vec := {x | x ∈ region ∧ 0 < x 1}

theorem patch_open : IsOpen patch := region_open.inter (isOpen_lt continuous_const
  (continuous_apply 1))

def du (i : Slot) (f : Scalar) (x : Vec) := D (conormal i x) f x

def iter : List Slot → Scalar → Scalar
  | [], f => f
  | i::I, f => du i (iter I f)

def U (x : Vec) : ℂ := ↑(x 0)

def coeff (a : Scalar) : Prop := ∀ x ∈ patch, ContDiffAt ℝ ∞ a x

variable {f g : Scalar} {x : Vec} {n k : ℕ} {i : Slot}

theorem conormal_reg (i : Slot) (n : WithTop ℕ∞) (x : Vec) :
    ContDiffAt ℝ n (conormal i) x := by
  unfold conormal
  by_cases hi : i=0 <;> simp [hi] <;> fun_prop

theorem du_reg (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (i : Slot) :
    ContDiffAt ℝ n (du i f) x :=
  (hf.fderiv_right (by simp)).clm_apply (conormal_reg i n x)

theorem iter_reg (I : List Slot) (hf : ContDiffAt ℝ k f x) (hk : n+I.length ≤ k) :
    ContDiffAt ℝ n (iter I f) x := by
  induction I generalizing n with
  | nil => exact hf.of_le (Nat.cast_le.mpr hk)
  | cons i I ih =>
    apply du_reg
    apply ih
    simp only [List.length_cons] at hk
    omega

theorem iter_diff (I : List Slot) (hf : ContDiffAt ℝ k f x) (hk : I.length < k) :
    DifferentiableAt ℝ (iter I f) x :=
  (iter_reg I hf (n:=1) (by omega)).differentiableAt (by simp)

theorem U_reg (x : Vec) (n : WithTop ℕ∞) : ContDiffAt ℝ n U x :=
  ofRealCLM.contDiff.contDiffAt.comp x ((coord 0).contDiff.contDiffAt)

theorem U_diff (x : Vec) : DifferentiableAt ℝ U x :=
  (U_reg x 1).differentiableAt one_ne_zero

theorem D_U (a x : Vec) : D a U x = ↑(a 0) :=
  DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x (coord 0).hasFDerivAt).fderiv a

theorem du_U (i : Slot) (x : Vec) : du i U x = if i=0 then U x else 0 := by
  rw [du,D_U]
  by_cases hi : i=0
  · simp [conormal,hi,U]
  · simp [conormal,hi,Ne.symm hi]

namespace coeff

theorem constant (c : ℂ) : coeff (fun _ => c) := fun _ _ => contDiffAt_const

theorem front : coeff U := fun _ _ => U_reg _ _

theorem real {a : Vec → ℝ} (ha : ∀ x ∈ patch, ContDiffAt ℝ ∞ a x) :
    coeff (fun x => ↑(a x)) :=
  fun x hx => ofRealCLM.contDiff.contDiffAt.comp x (ha x hx)

theorem add (hf : coeff f) (hg : coeff g) : coeff (fun x => f x + g x) :=
  fun x hx => (hf x hx).add (hg x hx)

theorem sub (hf : coeff f) (hg : coeff g) : coeff (fun x => f x - g x) :=
  fun x hx => (hf x hx).sub (hg x hx)

theorem neg (hf : coeff f) : coeff (fun x => -f x) := fun x hx => (hf x hx).neg

theorem mul (hf : coeff f) (hg : coeff g) : coeff (fun x => f x * g x) :=
  fun x hx => (hf x hx).mul (hg x hx)

theorem pow (hf : coeff f) (k : ℕ) : coeff (fun x => f x ^ k) := fun x hx => (hf x hx).pow k

theorem cnj (hf : coeff f) : coeff (fun x => starRingEnd ℂ (f x)) :=
  fun x hx => conjCLE.contDiff.contDiffAt.comp x (hf x hx)

theorem diff (hf : coeff f) (hx : x ∈ patch) : DifferentiableAt ℝ f x :=
  (hf x hx).differentiableAt (by simp)

theorem derivative (hf : coeff f) (i : Slot) : coeff (du i f) :=
  fun x hx => ((hf x hx).fderiv_right (by simp)).clm_apply (conormal_reg i ∞ x)

end coeff

/-- The real coefficients of a model vector expressed in conormal directions. -/
def vectorCoeff (m : Mode) (x : Vec) : Slot → ℝ :=
  ![m.dilation-m.boost.harmonic x,m.vector x 1,m.vector x 2,m.vector x 3]

theorem vectorCoeff_smooth (m : Mode) (i : Slot) :
    coeff (fun x => ↑(vectorCoeff m x i)) := by
  apply coeff.real
  intro x hx
  have he := contDiffAt_pi.mp (m.vector_reg hx.1 ∞)
  fin_cases i
  · exact contDiffAt_const.sub (m.boost.harmonic_reg x ∞)
  · exact he 1
  · exact he 2
  · exact he 3

theorem vector_decomp (m : Mode) (x : Vec) :
    m.vector x = ∑ i, vectorCoeff m x i • conormal i x := by
  funext i
  fin_cases i <;> simp [vectorCoeff,Fin.sum_univ_four,conormal,Mode.vector,mul_comm]

theorem D_vector (m : Mode) (f : Scalar) (x : Vec) :
    D (m.vector x) f x = ∑ i, (vectorCoeff m x i : ℂ) * du i f x := by
  rw [vector_decomp m x]
  simp only [D,du,map_sum,map_smul,real_smul]

theorem vector_coefficients (m : Mode) :
    coeff (fun x => (Lie.project (m.generator.A x)).A) ∧
    coeff (fun x => (Lie.project (m.generator.A x)).B) ∧ coeff m.leakage := by
  have he (i j : Slot) (x : Vec) (hx : x ∈ patch) :
      ContDiffAt ℝ ∞ (fun y => m.generator.A y i j) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (m.matrix_reg hx.1 ∞) i) j
  exact ⟨fun x hx => mk_regular ((he 0 0 x hx).div_const 2) ((he 2 3 x hx).neg.div_const 2),
    fun x hx => mk_regular ((he 0 2 x hx).div_const 2) ((he 0 3 x hx).div_const 2),
    fun _ hx => m.leakage_reg hx.1 ∞⟩

end Vacuum.Geometry.Spin.Spherical.Calc
