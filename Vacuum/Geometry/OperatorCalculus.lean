module

public import Vacuum.Geometry.ContractedBianchi
public import Vacuum.Geometry.TwoForm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Covariant derivatives and traces of endomorphism fields in one Lorentz
chart. These identities are used in deriving a geometric energy current
for two-forms. The connection is always the one computed from g.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

theorem D_smul {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : P → ℝ} {f : P → V} {p : P} (a : P) (hb : DifferentiableAt ℝ b p)
    (hf : DifferentiableAt ℝ f p) :
    D a (fun q => b q • f q) p = b p • D a f p + D a b p • f p := by
  rw [D,fderiv_fun_smul hb hf]
  rfl

theorem operatorTrace_add (A B : Operator) :
    operatorTrace (A + B) = operatorTrace A + operatorTrace B := by
  simp [operatorTrace, Finset.sum_add_distrib]

theorem operatorTrace_sub (A B : Operator) :
    operatorTrace (A - B) = operatorTrace A - operatorTrace B := by
  simp [operatorTrace, Finset.sum_sub_distrib]

theorem operatorTrace_cycle (A B : Operator) :
    operatorTrace (A.comp B) = operatorTrace (B.comp A) :=
  trace_product A.toLinearMap B.toLinearMap

theorem operatorTrace_diff {A : Vec → Operator} {x : Vec} (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => operatorTrace (A y)) x :=
  DifferentiableAt.fun_sum fun i _ => (coord i).differentiableAt.comp x
    (ha.clm_apply (differentiableAt_const (axis i)))

theorem D_operatorTrace {A : Vec → Operator} {x : Vec}
    (ha : DifferentiableAt ℝ A x) (a : Vec) :
    D a (fun y => operatorTrace (A y)) x = operatorTrace (D a A x) := by
  have h (i : Fin 4) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => A y (axis i) i) x :=
    (coord i).differentiableAt.comp x (ha.clm_apply (differentiableAt_const (axis i)))
  unfold operatorTrace
  rw [D_sum a h]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_component a i (ha.clm_apply (differentiableAt_const (axis i))), D_apply_const a ha]

namespace Lorentz

variable (M : Lorentz) {x : Vec} {A B : Vec → Operator} {X Y : Vec → Vec}

/-- Raised dual coordinate covectors g⁻¹(dxⁱ). -/
def raised (x : Vec) (i : Fin 4) : Vec := M.sharp x (coord i)

theorem raised_pair (hx : x ∈ M.domain) (i : Fin 4) (u : Vec) :
    M.g x (M.raised x i) u = u i := by rw [raised,M.lower_sharp hx, coord_apply]

theorem raised_expand (hx : x ∈ M.domain) (u : Vec) :
    ∑ i, M.g x (axis i) u • M.raised x i = u := by
  apply M.g_ext hx
  intro v
  rw [map_sum, sum_apply]
  simp_rw [map_smul, smul_apply, smul_eq_mul, M.raised_pair hx, M.g_symm hx (axis _)]
  exact sum_diagonal _ _

/-- Trace in the inverse coordinate basis. -/
theorem raised_trace (hx : x ∈ M.domain) (B : Vec →ₗ[ℝ] Vec) :
    ∑ i, M.g x (B (M.raised x i)) (axis i) = ∑ i, B (axis i) i := by
  have e (j : Fin 4) : B (axis j) j =
      ∑ i, M.g x (axis i) (axis j) * B (M.raised x i) j := by
    conv_lhs => rw [← M.raised_expand hx (axis j), map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_diagonal, M.g_symm hx]

/-- Endomorphism covariant derivative. -/
def nablaOp (A : Vec → Operator) (x a : Vec) : Operator :=
  D a A x + (M.Γ x a).comp (A x) - (A x).comp (M.Γ x a)

theorem nablaOp_apply (A : Vec → Operator) (x a v : Vec) :
    M.nablaOp A x a v = D a A x v + M.Γ x a (A x v) - A x (M.Γ x a v) := rfl

theorem nablaOp_trace (ha : DifferentiableAt ℝ A x) (a : Vec) :
    operatorTrace (M.nablaOp A x a) = D a (fun y => operatorTrace (A y)) x := by
  rw [nablaOp, operatorTrace_sub, operatorTrace_add, D_operatorTrace ha,
    operatorTrace_cycle, add_sub_cancel_right]

theorem nablaOp_comp (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) (a : Vec) :
    M.nablaOp (fun y => (A y).comp (B y)) x a =
      (M.nablaOp A x a).comp (B x) + (A x).comp (M.nablaOp B x a) := by
  ext v i
  simp only [nablaOp, D, fderiv_clm_comp ha hb, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    add_apply, sub_apply, Pi.sub_apply, Pi.add_apply, map_add, map_sub]
  abel

theorem D_trace_square (ha : DifferentiableAt ℝ A x) (a : Vec) :
    D a (fun y => operatorTrace ((A y).comp (A y))) x =
      2 * operatorTrace ((M.nablaOp A x a).comp (A x)) := by
  rw [← M.nablaOp_trace (ha.clm_comp ha), M.nablaOp_comp ha ha, operatorTrace_add,
    operatorTrace_cycle (A x), two_mul]

theorem cov_apply (ha : DifferentiableAt ℝ A x) (hY : DifferentiableAt ℝ Y x) (a : Vec) :
    M.cov id a (fun y => A y (Y y)) x =
      M.nablaOp A x a (Y x) + A x (M.cov id a Y x) := by
  rw [cov, cov, D_id, id_eq, D_apply a ha hY, nablaOp_apply, map_add]
  abel

theorem cov_sub (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (a : Vec) :
    M.cov id a (fun y => X y - Y y) x = M.cov id a X x - M.cov id a Y x := by
  rw [cov, cov, cov, D_sub a hX hY, map_sub]
  abel

theorem cov_smul {b : Vec → ℝ} (hb : DifferentiableAt ℝ b x)
    (hY : DifferentiableAt ℝ Y x) (a : Vec) :
    M.cov id a (fun y => b y • Y y) x =
      b x • M.cov id a Y x + D a b x • Y x := by
  rw [cov, cov, D_smul a hb hY, map_smul, smul_add]
  abel

/-- As a function of the differentiating direction, the derivative
evaluated on a fixed vector is linear. -/
def nablaOpRight (A : Vec → Operator) (x v : Vec) : Vec →ₗ[ℝ] Vec where
  toFun := fun a => M.nablaOp A x a v
  map_add' := by
    intro a b
    simp only [nablaOp_apply,D,map_add,add_apply]
    abel
  map_smul' := by
    intro r a
    simp only [nablaOp_apply,D,map_smul,smul_apply,RingHom.id_apply,smul_sub,smul_add]

end Lorentz
end Vacuum.Geometry
