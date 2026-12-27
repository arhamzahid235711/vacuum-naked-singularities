module

public import Vacuum.Geometry.NormalLift
public import Vacuum.Geometry.EquationLinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
Arbitrary Lie word applied to the one exceptional second-row source.
The scalar correction is exactly the unlifted vector-field word. The
proof keeps independent fields P as parameters in the expansion, so
the estimates obtained on compact sets have no P-dependent constants.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Repair

open Filter Set

variable {n : ℕ} {f : Family Scalar}

theorem remainder_bound (hf : ScalarBound n f) (m : Mode) :
    RowsBound scale (n+1) (fun P => remainder m (f P)) := by
  have he (h : ℕ) (i : Slot) := plain (Level.step hf i) h
  constructor <;> constructor <;> intro i <;> fin_cases i
  · exact Span.zero
  · exact (he 1 0).mul (leakage_coeff m).cnj.neg
  · exact Span.zero
  · exact Span.zero
  · exact (normal_term hf).mul ((coeff.constant 3).mul (beta_coeff m))
  · exact ((he 1 2).mul (angular_coeff m 2).neg).sub
      ((he 1 3).mul (angular_coeff m 3))
  · exact (he 2 0).mul ((coeff.constant 2).mul (leakage_coeff m))
  · exact Span.zero

def error (J : List Mode) (P : Scalar) (x : Vec) : Lie.Rows :=
  Lie.transported (words J) (exceptional P) x - exceptional (scalarWord J P) x

theorem identity (J : List Mode) (P : Scalar) (x : Vec) :
    Lie.transported (words J) (exceptional P) x =
      exceptional (scalarWord J P) x + error J P x := by
  rw [error,add_sub_cancel]

theorem step (J : List Mode) (m : Mode)
    (h : RowsBound scale J.length (error J)) {x : Vec} {P : Scalar}
    (hx : x ∈ patch) (hp : test (J.length+1) P x) :
    error (m::J) P x =
      m.generator.rows (error J P) x + remainder m (scalarWord J P) x := by
  have hs : ContDiffAt ℝ 2 (scalarWord J P) x := by
    have he := scalar_reg J hx hp (n:=2) (by omega)
    rwa [Nat.cast_ofNat] at he
  have hd : DifferentiableAt ℝ (exceptional (scalarWord J P)) x :=
    insertion.differentiableAt.comp x
      ((D_regular (axis 0) hs (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  have he : Lie.transported (words J) (exceptional P) =
      fun y => exceptional (scalarWord J P) y + error J P y := funext (identity J P)
  rw [error,words,List.map_cons,Lie.transported,← show words J = J.map Mode.generator from rfl,
    he,Lie.Generator.rows_add _ hd (h.diff hx hp),lift_exceptional m hx hs,scalarWord]
  abel

theorem correction (J : List Mode) : RowsBound scale J.length (error J) := by
  induction J with
  | nil =>
    apply RowsBound.zero.eq
    intro P x _ _
    simp [error,words,Lie.transported,scalarWord]
  | cons m J ih =>
    apply ((ih.lift m).add (remainder_bound (scalar_bound J) m)).eq
    exact fun _ _ hx hp => (step J m ih hx hp).symm

theorem correction_bound (J : List Mode) (i : Slot) {K : Set Vec} (hc : IsCompact K)
    (hk : K ⊆ patch) {e : Scalar → Vec → ℝ}
    (hp : ∀ I : List Slot, I.length ≤ J.length → Bound (test J.length) K e (iter I))
    (hn : i=0 → ∀ I : List Slot, I.length < J.length → Bound (test J.length) K e (raw I)) :
    Bound (test J.length) K e (fun P x => (error J P x).1 i) ∧
      Bound (test J.length) K e (fun P x => (error J P x).2 i) := by
  have he (f : Family Scalar) (h : terms J.length i.val f) : Bound (test J.length) K e f := by
    rcases h with ⟨I,hi,rfl⟩|⟨hz,I,hi,rfl⟩
    · exact hp I hi
    · exact hn (Fin.ext hz) I hi
  exact ⟨((correction J).left.get i).bound hc hk he,
    ((correction J).right.get i).bound hc hk he⟩

end Vacuum.Geometry.Spin.Spherical.Calc.Repair
