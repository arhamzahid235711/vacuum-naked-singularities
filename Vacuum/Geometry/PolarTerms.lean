module

public import Vacuum.Geometry.PairDivergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Exact algebraic cancellation of angular spin terms in each pair.
The comparison coefficients use the reciprocal area radius and the
two angular rotations. There is no normal-frame restriction at a point.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped ComplexConjugate

/-- The reciprocal radius and the connection g(∇ᵢ e₁,e₂) of the
model screen in the two real horizontal directions. -/
structure Polar where
  ρ : ℝ
  p : ℝ
  q : ℝ

namespace Polar

variable (U : Polar)

def Am : ℂ := ⟨U.q/2,-U.p/2⟩
def Abar : ℂ := ⟨-U.q/2,-U.p/2⟩

def Lrow (i : Slot) (a b : ℂ) : ℂ :=
  -(2 - 2 * (i.val : ℂ)) * U.Am * b - (i.val + 1 : ℂ) * ↑U.ρ * a

def Nrow (i : Slot) (a b : ℂ) : ℂ :=
  -(4 - 2 * (i.val : ℂ)) * U.Abar * a + (4 - (i.val : ℂ)) * ↑U.ρ * b

def frame (a b : ℂ) : ℝ :=
  normSq a * (2*U.ρ) + normSq b * (-2*U.ρ) + side₁ a b * U.q + side₂ a b * (-U.p)

/-- For pair zero this is 6/r times |b|². -/
def radial (i : Slot) (a b : ℂ) : ℝ :=
  2 * U.ρ * ((3 - (i.val:ℝ)) * normSq b - (i.val:ℝ) * normSq a)

theorem cancel (i : Slot) (a b : ℂ) :
    U.frame a b + work a b (U.Lrow i a b) (U.Nrow i a b) = U.radial i a b := by
  simp [frame,work,Lrow,Nrow,Am,Abar,side₁,side₂,radial,normSq_apply]
  ring

end Polar

variable (M : Lorentz) (E : Tetrad) (x : Vec) (U : Polar)

def frameError (a b : ℂ) : ℝ :=
  normSq a * (M.divergence (E 1) x - 2*U.ρ) +
  normSq b * (M.divergence (E 0) x + 2*U.ρ) +
  side₁ a b * (M.divergence (E 2) x - U.q) +
  side₂ a b * (M.divergence (E 3) x + U.p)

def pairError (i : Slot) (a b p q : ℂ) : ℝ :=
  frameError M E x U a b + work a b (p - U.Lrow i a b) (q - U.Nrow i a b)

/-- Both rows can be replaced by their exact geometric right-hand sides. -/
theorem split_identity (i : Slot) (a b p q : ℂ) :
    frameTerm M E x a b + work a b p q =
    U.radial i a b + pairError M E x U i a b p q := by
  rw [← U.cancel]
  unfold pairError frameTerm frameError Polar.frame work
  simp only [mul_sub,add_re,sub_re]
  ring

variable {M E x U} {f g : Vec → ℂ}

theorem FrameAt.polar_split (h : FrameAt M E x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (U : Polar) (i : Slot) :
    M.divergence (pairCurrent E f g) x =
      U.radial i (f x) (g x) + pairError M E x U i (f x) (g x)
        (principalL E f g x) (principalN E f g x) := by
  rw [h.pair_divergence hf hg,split_identity]

/-- All flat coefficient requirements in terms of the measured
connection of a null tetrad. The angular rotation is unrestricted. -/
structure PolarAt (M : Lorentz) (E : Tetrad) (x : Vec) (U : Polar) : Prop extends FrameAt M E x where
  parallel : ParallelN M E x
  alongL : coeff M E x (E 1 x) = ⟨0,0,0,0,0,0⟩
  first : coeff M E x (E 2 x) = ⟨0,-U.ρ,0,U.ρ,0,U.p⟩
  second : coeff M E x (E 3 x) = ⟨0,0,-U.ρ,0,U.ρ,U.q⟩

theorem PolarAt.polar_terms (h : PolarAt M E x U) (i : Slot) :
    let a := W M E x i.castSucc
    let b := W M E x i.succ
    TL M E x i.castSucc - Tm M E x i.succ = U.Lrow i a b ∧
      -TbarM M E x i.castSucc = U.Nrow i a b := by
  have za : (⟨0,0⟩:ℂ) = 0 := rfl
  have ha : onM M E x Coefficients.A = U.Am := by
    rw [onM,h.first,h.second]
    apply Complex.ext <;> simp [Coefficients.A,Polar.Am]
    ring
  have ha' : onBarM M E x Coefficients.A = U.Abar := by
    rw [onBarM,h.first,h.second]
    apply Complex.ext <;> simp [Coefficients.A,Polar.Abar]
  have hb : onM M E x Coefficients.B = 0 := by
    rw [onM,h.first,h.second]
    apply Complex.ext <;> simp [Coefficients.B]
  have hb' : onBarM M E x Coefficients.B = -↑U.ρ := by
    rw [onBarM,h.first,h.second]
    apply Complex.ext <;> simp [Coefficients.B]
  have hc : onM M E x Coefficients.C = ↑U.ρ := by
    rw [onM,h.first,h.second]
    apply Complex.ext <;> simp [Coefficients.C]
    ring
  have hc' : onBarM M E x Coefficients.C = 0 := by
    rw [onBarM,h.first,h.second]
    apply Complex.ext <;> simp [Coefficients.C]
    ring
  have hn : next (W M E x) i.castSucc = W M E x i.succ := by fin_cases i <;> rfl
  have hp : prev (W M E x) i.succ = W M E x i.castSucc := by fin_cases i <;> rfl
  simp only [TL,Tm,TbarM,h.alongL,ha,hb,hc,ha',hb',hc',Polar.Lrow,Polar.Nrow,
    term,hn,hp,Coefficients.A,Coefficients.B,Coefficients.C,zero_div,neg_zero,za,
    Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  constructor <;> ring

theorem PolarAt.frame_zero (h : PolarAt M E x U) (a b : ℂ) : frameError M E x U a b = 0 := by
  have hL : boost M E 1 x = 0 := congrArg Coefficients.h h.alongL
  have hn : trN M E x = -2*U.ρ := by
    have e : rot M E 2 0 2 x = -U.ρ := congrArg Coefficients.n₁ h.first
    have e' : rot M E 3 0 3 x = -U.ρ := congrArg Coefficients.n₂ h.second
    rw [trN,e,e']; ring
  have hl : trL M E x = 2*U.ρ := by
    have e : rot M E 2 1 2 x = U.ρ := congrArg Coefficients.l₁ h.first
    have e' : rot M E 3 1 3 x = U.ρ := congrArg Coefficients.l₂ h.second
    rw [trL,e,e']; ring
  have h₂ : rot M E 1 0 2 x = 0 := congrArg Coefficients.n₁ h.alongL
  have h₃ : rot M E 1 0 3 x = 0 := congrArg Coefficients.n₂ h.alongL
  have hp : rot M E 2 2 3 x = U.p := congrArg Coefficients.p h.first
  have hq : rot M E 3 2 3 x = U.q := congrArg Coefficients.p h.second
  rw [frameError,h.div_N h.parallel,h.div_L,h.here.divergence,h.here.divergence,
    h.parallel.rot_zero,h.parallel.rot_zero,h.skew 1 2 0,h.skew 1 3 0,h.diag,h.diag,
    h.skew 2 3 2,h₂,h₃,hp,hq,hL,hn,hl]
  ring

/-- The flat divergence identity with unrestricted screen rotation,
for every solution of the model pair equations. -/
theorem PolarAt.model_pair (h : PolarAt M E x U) {f g : Vec → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Slot)
    (hl : principalL E f g x = U.Lrow i (f x) (g x))
    (hn : principalN E f g x = U.Nrow i (f x) (g x)) :
    M.divergence (pairCurrent E f g) x = U.radial i (f x) (g x) := by
  rw [h.polar_split hf hg U i,hl,hn,pairError,h.frame_zero]
  simp [work]

end Vacuum.Geometry.Spin
