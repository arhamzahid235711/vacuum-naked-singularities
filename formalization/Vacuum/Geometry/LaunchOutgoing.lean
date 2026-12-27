module

public import Vacuum.Geometry.LaunchFlux
public import Vacuum.Geometry.FrontPhysicalGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial jets for the three physical front equations. The model
expansion error vanishes on the moving front only. Its conormal jets
there vanish by genuine tangential equality of germs. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {n m : ℕ} {x : Vec}

namespace Trial

theorem trL_cmp (hm : m+1 ≤ n) :
    RClose (base n) m (fun p => trL p.M p.E) (fun _ => trL spacetime field) :=
  (rotation hm 2 1 2).add (rotation hm 3 1 3)

theorem boost_cmp (hm : m+1 ≤ n) (i : Slot) :
    RClose (base n) m (fun p => boost p.M p.E i) (fun _ => boost spacetime field i) :=
  (rotation hm i 0 1).neg.div 2

theorem gradient_cmp (hm : m+2 ≤ n) (i : Slot) :
    RClose (base n) m (fun p => compensated p.M p.E i)
      (fun _ => compensated spacetime field i) :=
  (RClose.along (X:=fun p : Trial n => p.E i) (Y:=fun _ => field i)
    (trL_cmp hm) (fun j => (frame n i j).of_le (by omega))).add
      ((trL_cmp (by omega)).mul (boost_cmp (by omega) i))

theorem shear_cmp (hm : m+1 ≤ n) :
    Close (base n) m (fun p => Front.shear p.M p.E) (fun _ => Front.shear spacetime field) :=
  (((rotation hm 2 1 2).sub (rotation hm 3 1 3)).div 2).complex
    (((rotation hm 2 1 3).add (rotation hm 3 1 2)).div 2)

theorem expansion_cmp (hm : m+1 ≤ n) :
    Close (base n) m (fun p => Front.expansion p.M p.E)
      (fun _ => Front.expansion spacetime field) :=
  Close.sub ((trL_cmp hm).div 2) (model _ _ Front.reciprocal_coeff)

end Trial

theorem model_trace (h : x ∈ region) :
    trL spacetime field x = (polar x).ρ + (polar x).ρ :=
  congrArg₂ (·+·) (congrArg Coefficients.l₁ (model h).first)
    (congrArg Coefficients.l₂ (model h).second)

theorem model_shear (h : x ∈ region) : Front.shear spacetime field x = 0 := by
  have h₁ : rot spacetime field 2 1 2 x = (polar x).ρ := congrArg Coefficients.l₁ (model h).first
  have h₂ : rot spacetime field 2 1 3 x = 0 := congrArg Coefficients.l₂ (model h).first
  have h₃ : rot spacetime field 3 1 3 x = (polar x).ρ := congrArg Coefficients.l₂ (model h).second
  have h₄ : rot spacetime field 3 1 2 x = 0 := congrArg Coefficients.l₁ (model h).second
  apply Complex.ext <;> simp [Front.shear,shapeShear,h₁,h₂,h₃,h₄]

theorem model_gradient (h : x ∈ region) {i : Slot} (hi : Horizontal i) :
    compensated spacetime field i x = 0 := by
  have hb : boost spacetime field i x = 0 := by
    rcases hi with rfl|rfl
    · exact congrArg Coefficients.h (model h).first
    exact congrArg Coefficients.h (model h).second
  have hm : trL spacetime field =ᶠ[𝓝 x] (fun y => (polar y).ρ + (polar y).ρ) :=
    (region_open.eventually_mem h).mono fun _ hy => model_trace hy
  have hd : DifferentiableAt ℝ (fun y => (polar y).ρ) x :=
    by
      have h₀ := (radius_diff x).inv (radius_pos h).ne'
      simp only [polar,one_div]
      exact h₀
  have hx : D (field i x) (fun y => (polar y).ρ) x = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← D_ofReal hd]
    change D (field i x) rho x = 0
    rw [rho_derivative h]
    rcases hi with rfl|rfl <;> simp [field]
  simp only [compensated,hb,mul_zero,add_zero,D_congr hm,D_add _ hd hd,hx]

theorem model_expansion (h : x ∈ region) (hx : x 0 = 0) :
    Front.expansion spacetime field x = 0 := by
  rw [Front.expansion,model_trace h,Front.reciprocal]
  simp only [polar,radius,hx,sub_zero,one_div]
  push_cast
  ring

namespace FrontData

def component : Front.Channel → Lorentz → Tetrad → Scalar
  | .trace => Front.expansion
  | .shear => Front.shear
  | .compensated => Front.gradient

theorem compare (t : Front.Channel) (hm : m+2 ≤ n) :
    Close (Trial.base n) m (fun p => component t p.M p.E)
      (fun _ => component t spacetime field) := by
  cases t
  · exact Trial.expansion_cmp (by omega)
  · exact Trial.shear_cmp (by omega)
  exact (Trial.gradient_cmp hm 2).complex (Trial.gradient_cmp hm 3)

theorem vanish (t : Front.Channel) (h : x ∈ region) (hx : x 0 = 0) :
    component t spacetime field x = 0 := by
  cases t
  · exact model_expansion h hx
  · exact model_shear h
  apply Complex.ext
  · exact model_gradient h (.inl rfl)
  exact model_gradient h (.inr rfl)

end FrontData
end Vacuum.Geometry.Spin.Spherical.Launch
