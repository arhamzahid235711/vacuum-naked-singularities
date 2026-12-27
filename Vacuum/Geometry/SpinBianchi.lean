module

public import Vacuum.Geometry.SpinDerivative
import Mathlib.Tactic.Ring

/-!
The full vacuum system (1) in MS-2a from metric curvature. The signed
directions m=e₁+i e₂ and m̄=e₁−i e₂ act by complex linear extension of
derivatives in real directions. No optical equation is used here.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex

variable (M : Lorentz) (E : Tetrad) (x : Vec)

/-- Complex linear extension to m of a real-direction coefficient. -/
def onM (f : Coefficients → ℂ) : ℂ :=
  f (coeff M E x (E 2 x)) + I * f (coeff M E x (E 3 x))

def onBarM (f : Coefficients → ℂ) : ℂ :=
  f (coeff M E x (E 2 x)) - I * f (coeff M E x (E 3 x))

def mW (i : Fin 5) : ℂ := dW M E x (E 2 x) i + I * dW M E x (E 3 x) i

def barMW (i : Fin 5) : ℂ := dW M E x (E 2 x) i - I * dW M E x (E 3 x) i

def TL : Pack :=
  let c := coeff M E x (E 1 x)
  term c.A c.B c.C (W M E x)

def Tm : Pack :=
  term (onM M E x Coefficients.A) (onM M E x Coefficients.B)
    (onM M E x Coefficients.C) (W M E x)

def TbarM : Pack :=
  term (onBarM M E x Coefficients.A) (onBarM M E x Coefficients.B)
    (onBarM M E x Coefficients.C) (W M E x)

variable {M E x}

theorem Tm_split (i : Fin 5) :
    Tm M E x i =
      (let c := coeff M E x (E 2 x)
       term c.A c.B c.C (W M E x) i) +
      I * (let c := coeff M E x (E 3 x)
           term c.A c.B c.C (W M E x) i) := by
  simp only [Tm,term,onM]
  ring

theorem TbarM_split (i : Fin 5) :
    TbarM M E x i =
      (let c := coeff M E x (E 2 x)
       term c.A c.B c.C (W M E x) i) -
      I * (let c := coeff M E x (E 3 x)
           term c.A c.B c.C (W M E x) i) := by
  simp only [TbarM,term,onBarM]
  ring

/-- All four pairs, with exactly the weights 4−2h,4−h,h. -/
theorem FrameAt.bianchi_pairs (h : FrameAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hp : ParallelN M E x) (i : Fin 4) :
    dW M E x (E 1 x) i.castSucc - mW M E x i.succ = TL M E x i.castSucc - Tm M E x i.succ ∧
    dW M E x (E 0 x) i.succ - barMW M E x i.castSucc = -TbarM M E x i.castSucc := by
  have e := principal (covSlots M E x) (fun _ => h.here.cov_weyl hv h₃ _) (h.here.bianchi h₃) i
  simp only [alongL,alongN,covSlots] at e
  constructor
  · simp only [mW,TL,Tm_split,h.dW_eq hv h₃,Pi.add_apply]
    linear_combination e.1
  · simp only [barMW,TbarM_split,h.dW_eq hv h₃,Pi.add_apply,hp.terms_zero]
    linear_combination e.2

/-- The first equation, exposed in the order used by the extreme
curvature estimate, retaining the sign of CₘW₀. -/
theorem FrameAt.extreme (h : FrameAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) :
    let c := coeff M E x (E 1 x)
    let Am := onM M E x Coefficients.A
    let Bm := onM M E x Coefficients.B
    let Cm := onM M E x Coefficients.C
    let w := W M E x
    dW M E x (E 1 x) 0 = mW M E x 1 + (4*c.A*w 0 + 4*c.B*w 1) -
      (2*Am*w 1 + 3*Bm*w 2 + Cm*w 0) := by
  have e := (principal (covSlots M E x) (fun _ => h.here.cov_weyl hv h₃ _)
    (h.here.bianchi h₃) 0).1
  change read (covComponents M E x (E 1 x)) 0 -
    (read (covComponents M E x (E 2 x)) 1 + I * read (covComponents M E x (E 3 x)) 1) = 0 at e
  simp only [mW,h.dW_eq hv h₃, Pi.add_apply,onM]
  norm_num [term,next,prev]
  linear_combination e

/-- Along a characteristic with velocity vL this is the derivative input
for the signed, weighted transport estimate. It does not require the
remaining frame to be parallel along N. -/
theorem extreme_along {r : ℝ → Vec} {v t : ℝ}
    (h : FrameAt M E (r t)) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g (r t)) (hr : HasDerivAt r (v • E 1 (r t)) t) :
    let x := r t
    let c := coeff M E x (E 1 x)
    let Am := onM M E x Coefficients.A
    let Bm := onM M E x Coefficients.B
    let Cm := onM M E x Coefficients.C
    let w := W M E x
    HasDerivAt (fun s => W M E (r s) 0)
      (v • (mW M E x 1 + (4*c.A*w 0 + 4*c.B*w 1) -
        (2*Am*w 1 + 3*Bm*w 2 + Cm*w 0))) t := by
  have hd := (h.W_diff h₃ 0).hasFDerivAt.comp_hasDerivAt t hr
  rw [map_smul] at hd
  change HasDerivAt _ (v • dW M E (r t) (E 1 (r t)) 0) t at hd
  rw [h.extreme hv h₃] at hd
  exact hd

theorem measured_coefficient (M : Lorentz) (E : Tetrad) (x : Vec) :
    2 * (coeff M E x (E 1 x)).A.re = (coeff M E x (E 1 x)).h ∧
    2 * (onM M E x Coefficients.C).re =
      connection M E x (E 2 x) 1 2 + connection M E x (E 3 x) 1 3 := by
  simp [onM,Coefficients.A,Coefficients.C,coeff,Complex.mul_re]
  constructor <;> ring

end Vacuum.Geometry.Spin
