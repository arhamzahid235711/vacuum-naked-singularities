module

public import Vacuum.Geometry.ConormalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Filtration of arbitrary iterated Lie derivatives of the curvature
array. Every jump from input k to output h>k carries u^(h−k).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex

variable {Q : Type*} {B : Scale Q} {n h : ℕ} {f : Family Q} {Y : Q → Vec → Pack}

def alpha (m : Mode) (x : Vec) := (Lie.project (m.generator.A x)).A
def beta (m : Mode) (x : Vec) := (Lie.project (m.generator.A x)).B
def gamma (m : Mode) (x : Vec) := (Lie.project (m.generator.A x)).C

theorem alpha_coeff (m : Mode) : coeff (alpha m) := (vector_coefficients m).1
theorem beta_coeff (m : Mode) : coeff (beta m) := (vector_coefficients m).2.1
theorem leakage_coeff (m : Mode) : coeff m.leakage := (vector_coefficients m).2.2

theorem gamma_coeff (m : Mode) : coeff (gamma m) := by
  have he : gamma m = fun x => U x*m.leakage x := funext m.lowering
  rw [he]
  exact coeff.front.mul (leakage_coeff m)

theorem Level.gamma_raise (hf : Level B n h f) (m : Mode) :
    Level B n (h+1) (fun q x => gamma m x * f q x) := by
  apply ((Level.raise hf).mul (leakage_coeff m)).congr
  intro q x
  rw [gamma,m.lowering,U]
  ring

structure PackBound (B : Scale Q) (n : ℕ) (Y : Q → Vec → Pack) : Prop where
  get : ∀ i : Fin 5, Level B n i.val (fun q x => Y q x i)

namespace PackBound

variable (hy : PackBound B n Y)
include hy

theorem diff {q : Q} {x : Vec} (hx : x ∈ patch) (hr : B.test (n+1) q x) :
    DifferentiableAt ℝ (Y q) x :=
  differentiableAt_pi.mpr fun i => Level.diff (hy.get i) q x hx hr

theorem high (i : Fin 5) : Level B n i.val (fun q x => next (Y q x) i) := by
  fin_cases i
  · exact Level.lower (hy.get 1)
  · exact Level.lower (hy.get 2)
  · exact Level.lower (hy.get 3)
  · exact Level.lower (hy.get 4)
  · exact Span.zero

theorem low (m : Mode) (i : Fin 5) :
    Level B n i.val (fun q x => gamma m x * prev (Y q x) i) := by
  fin_cases i
  · exact Span.zero.congr (by simp [prev])
  · exact Level.gamma_raise (hy.get 0) m
  · exact Level.gamma_raise (hy.get 1) m
  · exact Level.gamma_raise (hy.get 2) m
  · exact Level.gamma_raise (hy.get 3) m

theorem action (m : Mode) (i : Fin 5) :
    Level B n i.val (fun q x => Lie.action (m.generator.A x) (Y q x) i) := by
  have h₁ := ((hy.get i).mul (alpha_coeff m)).const_mul (4-2*(i.val:ℂ))
  have h₂ := ((hy.high i).mul (beta_coeff m)).const_mul (4-(i.val:ℂ))
  have h₃ := (hy.low m i).const_mul (i.val:ℂ)
  apply ((h₁.add h₂).add h₃).congr
  intro q x
  simp only [Lie.action,term,alpha,beta,gamma,mul_assoc]

theorem lift (m : Mode) :
    PackBound B (n+1) (fun q => m.generator.lift (Y q)) := by
  constructor
  intro i
  apply ((Level.move (hy.get i) m).add (Level.persist (hy.action m i))).eq
  intro q x hx hr
  rw [Lie.Generator.lift,Pi.add_apply,Lie.D_pi _ (hy.diff hx hr)]
  rfl

theorem iterated (J : List Mode) :
    PackBound B (n+J.length) (fun q => Lie.lifted (words J) (Y q)) := by
  induction J with
  | nil => exact hy
  | cons m J ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact ih.lift m

end PackBound

def packInputs : Inputs (Vec → Pack) (Fin 5) := ⟨fun i Y x => Y x i,Fin.val⟩

theorem filtration (J : List Mode) (i : Fin 5) :
    Span (packInputs.regular J.length) (packInputs.basic J.length i.val)
      (fun Y x => Lie.lifted (words J) Y x i) := by
  have h : PackBound packInputs.scale 0 id := ⟨packInputs.original⟩
  have hs := (h.iterated J).get i
  rw [Nat.zero_add] at hs
  exact hs

end Vacuum.Geometry.Spin.Spherical.Calc
