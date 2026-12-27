module

public import Vacuum.Geometry.DefectBracket

/-!
Bounds for the first-order row error with a general conormal velocity,
and with its bracket with a Lorentz generator. Both cases have the same
derivative budget.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex
open scoped ComplexConjugate

variable {Q : Type*} {B : Scale Q} {n : ℕ} {R : Q → Vec → Lie.Rows}
    {Y : Q → Vec → Pack} {T : Q → Vec → Lie.Jet}

theorem RowsBound.primed (hr : RowsBound B n R) (m : Mode) :
    RowsBound B n (fun q x => Lie.primed (m.generator.A x) (R q x)) := by
  constructor <;> constructor <;> intro i
  · exact ((hr.left.cubic m i).sub ((hr.left.get i).mul (alpha_coeff m).cnj)).sub
      ((hr.right.get i).mul (gamma_coeff m).cnj)
  · exact ((hr.right.cubic m i).add ((hr.right.get i).mul (alpha_coeff m).cnj)).sub
      ((hr.left.get i).mul (beta_coeff m).cnj)

theorem RowsBound.smul (hr : RowsBound B n R) (s : ℝ) :
    RowsBound B n (fun q x => s • R q x) := by
  constructor <;> constructor <;> intro i
  · simpa only [Prod.smul_fst,Pi.smul_apply,real_smul] using (hr.left.get i).const_mul s
  · simpa only [Prod.smul_snd,Pi.smul_apply,real_smul] using (hr.right.get i).const_mul s

theorem PackBound.acted (hy : PackBound B n Y) (m : Mode) :
    PackBound B n (fun q x => Lie.action (m.generator.A x) (Y q x)) :=
  ⟨hy.action m⟩

theorem symbol_bound (ht : ∀ i, PackBound B n (fun q x => T q x i)) :
    RowsBound B n (fun q x => Lie.symbol (T q x)) := by
  have he (a h : Slot) : Level B n h.val (fun q x => T q x a h.castSucc) :=
    (ht a).get h.castSucc
  have hf (a h : Slot) : Level B n h.val (fun q x => T q x a h.succ) :=
    Level.lower ((ht a).get h.succ)
  exact ⟨⟨fun i => (he 1 i).sub ((hf 2 i).add ((hf 3 i).const_mul I))⟩,
    ⟨fun i => (hf 0 i).sub ((he 2 i).sub ((he 3 i).const_mul I))⟩⟩

namespace Defect

variable {F : (Vec → Pack) → Vec → Pack} (hy : PackBound packInputs.scale n F)

theorem test.pack {q : Data} {x : Vec} (h : test (n+1) q x) :
    packInputs.scale.test (n+1) q.2 x :=
  fun i => (h.curvature i).of_le (Nat.cast_le.mpr (Nat.le_succ _))

theorem test.velocity {q : Data} {x : Vec} (h : test (n+1) q x) (i j : Slot) :
    DifferentiableAt ℝ (q.1 i j) x := (h.1 i j).differentiableAt (by simp)

include hy

theorem principal :
    RowsBound scale (n+1) (fun q => Lie.principalPart (drift q.1) (F q.2)) := by
  apply symbol_bound
  intro i
  constructor
  intro r
  have he (j : Slot) := multiply (Level.persist (velocities.original (i,j)))
    (Level.step (hy.get r) j)
  apply (Span.sum Finset.univ he).eq
  intro q x hx hr
  rw [Lie.rawJet,Lie.D_pi _ (hy.diff hx (test.pack hr)),drift_apply]
  rfl

def brackets (m : Mode) (b : Drift) : Tetrad := fun i => br m.vector (drift b i)

theorem bracket (m : Mode) :
    RowsBound scale (n+1) (fun q => Lie.principalPart (brackets m q.1) (F q.2)) := by
  apply symbol_bound
  intro i
  constructor
  intro r
  have he (j : Slot) := multiply (Level.move (velocities.original (i,j)) m)
    (Level.step (hy.get r) j)
  have hf (j : Slot) := multiply (Level.persist (velocities.original (i,j)))
    (Span.sum Finset.univ (fun k => (Level.step (hy.get r) k).mul (vector_deriv m j k)))
  apply ((Span.sum Finset.univ he).sub (Span.sum Finset.univ hf)).eq
  intro q x hx hr
  rw [Lie.rawJet,Lie.D_pi _ (hy.diff hx (test.pack hr)),brackets,
    bracket_apply m hx (test.velocity hr)]
  rfl

end Defect
end Vacuum.Geometry.Spin.Spherical.Calc
