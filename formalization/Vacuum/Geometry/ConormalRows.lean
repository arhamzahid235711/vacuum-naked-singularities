module

public import Vacuum.Geometry.ConormalLift
import Mathlib.Tactic.FinCases

/-!
Filtration for infinitesimal equation lifts, including the conjugate
primed slot. The ordinary grade is the pair number. The stronger
divisibility from the second to the first row is recorded separately.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex
open scoped ComplexConjugate

variable {Q : Type*} {B : Scale Q} {n h : ℕ} {f : Family Q}
  {Y : Q → Vec → Lie.Quad} {R : Q → Vec → Lie.Rows}

theorem Level.bar_gamma_raise (hf : Level B n h f) (m : Mode) :
    Level B n (h+1) (fun q x => conj (gamma m x) * f q x) := by
  apply ((Level.raise hf).mul (leakage_coeff m).cnj).congr
  intro q x
  rw [gamma,m.lowering,U,map_mul,conj_ofReal]
  ring

structure QuadBound (B : Scale Q) (n : ℕ) (Y : Q → Vec → Lie.Quad) : Prop where
  get : ∀ i : Slot, Level B n i.val (fun q x => Y q x i)

namespace QuadBound

variable (hy : QuadBound B n Y)
include hy

theorem diff {q : Q} {x : Vec} (hx : x ∈ patch) (hr : B.test (n+1) q x) :
    DifferentiableAt ℝ (Y q) x :=
  differentiableAt_pi.mpr fun i => Level.diff (hy.get i) q x hx hr

theorem high (i : Slot) : Level B n i.val (fun q x => Lie.higher (Y q x) i) := by
  fin_cases i
  · exact Level.lower (hy.get 1)
  · exact Level.lower (hy.get 2)
  · exact Level.lower (hy.get 3)
  · exact Span.zero

theorem low (m : Mode) (i : Slot) :
    Level B n i.val (fun q x => gamma m x * Lie.lower (Y q x) i) := by
  fin_cases i
  · exact Span.zero.congr (by simp [Lie.lower])
  · exact Level.gamma_raise (hy.get 0) m
  · exact Level.gamma_raise (hy.get 1) m
  · exact Level.gamma_raise (hy.get 2) m

theorem cubic (m : Mode) (i : Slot) :
    Level B n i.val
      (fun q x => Lie.cubic (Lie.project (m.generator.A x)) (Y q x) i) := by
  have h₁ := ((hy.get i).mul (alpha_coeff m)).const_mul (3-2*(i.val:ℂ))
  have h₂ := ((hy.high i).mul (beta_coeff m)).const_mul (3-(i.val:ℂ))
  have h₃ := (hy.low m i).const_mul (i.val:ℂ)
  apply ((h₁.add h₂).add h₃).congr
  intro q x
  simp only [Lie.cubic,alpha,beta,gamma,mul_assoc]

end QuadBound

theorem D_left {R : Vec → Lie.Rows} {x : Vec} (hr : DifferentiableAt ℝ R x)
    (a : Vec) (i : Slot) : (D a R x).1 i = D a (fun y => (R y).1 i) x := by
  let l : Lie.Rows →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Lie.Quad Lie.Quad)
  exact DFunLike.congr_fun (l.comp_hasFDerivAt hr.hasFDerivAt).fderiv.symm a

theorem D_right {R : Vec → Lie.Rows} {x : Vec} (hr : DifferentiableAt ℝ R x)
    (a : Vec) (i : Slot) : (D a R x).2 i = D a (fun y => (R y).2 i) x := by
  let l : Lie.Rows →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Lie.Quad Lie.Quad)
  exact DFunLike.congr_fun (l.comp_hasFDerivAt hr.hasFDerivAt).fderiv.symm a

structure RowsBound (B : Scale Q) (n : ℕ) (R : Q → Vec → Lie.Rows) : Prop where
  left : QuadBound B n (fun q x => (R q x).1)
  right : QuadBound B n (fun q x => (R q x).2)

namespace RowsBound

variable (hr : RowsBound B n R)
include hr

theorem diff {q : Q} {x : Vec} (hx : x ∈ patch) (ht : B.test (n+1) q x) :
    DifferentiableAt ℝ (R q) x :=
  (hr.left.diff hx ht).prodMk (hr.right.diff hx ht)

theorem lift (m : Mode) : RowsBound B (n+1) (fun q => m.generator.rows (R q)) := by
  constructor <;> constructor <;> intro i
  · have h₁ := (hr.left.cubic m i).sub ((hr.left.get i).mul (alpha_coeff m).cnj)
    have h₂ := h₁.sub ((hr.right.get i).mul (gamma_coeff m).cnj)
    have h₃ := (hr.left.get i).const_mul (m.dilation:ℂ)
    apply (((Level.move (hr.left.get i) m).add (Level.persist h₂)).add
      (Level.persist h₃)).eq
    intro q x hx ht
    simp only [Lie.Generator.rows,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,
      D_left (hr.diff hx ht),real_smul]
    rfl
  · have h₁ := (hr.right.cubic m i).add ((hr.right.get i).mul (alpha_coeff m).cnj)
    have h₂ := h₁.sub ((hr.left.get i).mul (beta_coeff m).cnj)
    have h₃ := (hr.right.get i).const_mul (m.dilation:ℂ)
    apply (((Level.move (hr.right.get i) m).add (Level.persist h₂)).add
      (Level.persist h₃)).eq
    intro q x hx ht
    simp only [Lie.Generator.rows,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      D_right (hr.diff hx ht),real_smul]
    rfl

theorem iterated (J : List Mode) :
    RowsBound B (n+J.length) (fun q => Lie.transported (words J) (R q)) := by
  induction J with
  | nil => exact hr
  | cons m J ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact ih.lift m

end RowsBound

def rowInputs : Inputs (Vec → Lie.Rows) (Bool × Slot) :=
  ⟨fun i R x => if i.1 then (R x).1 i.2 else (R x).2 i.2,fun i => i.2.val⟩

theorem row_filtration (J : List Mode) :
    RowsBound rowInputs.scale J.length (fun R => Lie.transported (words J) R) := by
  have h : RowsBound rowInputs.scale 0 id :=
    ⟨⟨fun i => rowInputs.original (true,i)⟩,⟨fun i => rowInputs.original (false,i)⟩⟩
  have hs := h.iterated J
  rw [Nat.zero_add] at hs
  exact hs

end Vacuum.Geometry.Spin.Spherical.Calc
