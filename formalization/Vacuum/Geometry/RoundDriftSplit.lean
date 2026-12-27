module

public import Vacuum.Geometry.RayDrift
public import Vacuum.Geometry.RoundDrift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two angular directions carry no ∂v component in this gauge.
The remaining drift uses exactly the coefficients of (9), including
c/u before the conormal differentiation. The rotation error is
recovered without differentiating the horizontal frame.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec} {i : Slot}

def pushed (E : Tetrad) (i : Slot) (f : Scalar) (x : Vec) :=
  ↑(velocity E i 0 x) * du 0 f x + ↑(velocity E i 2 x) * du 2 f x +
    ↑(velocity E i 3 x) * du 3 f x

theorem projected (h : ClassicalAt M E n x) (hi : Horizontal i) :
    ∀ᶠ y in 𝓝 x, E i y 1 = 0 := by
  filter_upwards [h.dual,h.frame_near] with y hy hf
  have he := (hy (E i y)).symm.trans (hf.here.gram 0 i)
  rcases hi with rfl|rfl <;> simp [normalGram] at he <;> linarith

theorem pushed_eq (hi : Horizontal i) (hu : x 0 ≠ 0) (hv : E i x 1 = 0) (f : Scalar) :
    D ((E-field) i x) f x = pushed E i f x := by
  have ht : velocity E i 1 x = 0 := by
    rcases hi with rfl|rfl <;> simp [velocity,field,hv]
  rw [← velocity_eq E hu i]
  simp [Defect.drift,Fin.sum_univ_succ,ht,pushed,D,du,Complex.real_smul,add_assoc]

theorem pushed_md (h : ClassicalAt M E n x) (f : Scalar) :
    (fun y => mD (E-field) y f) =ᶠ[𝓝 x]
      fun y => pushed E 2 f y + I * pushed E 3 f y := by
  filter_upwards [projected h (.inl rfl),projected h (.inr rfl),
    (continuous_apply 0).continuousAt.eventually (eventually_ne_nhds h.off)]
    with y ha hb hu
  rw [mD,pushed_eq (.inl rfl) hu ha,pushed_eq (.inr rfl) hu hb]

theorem pushed_bar (h : ClassicalAt M E n x) (f : Scalar) :
    (fun y => barMD (E-field) y f) =ᶠ[𝓝 x]
      fun y => pushed E 2 f y - I * pushed E 3 f y := by
  filter_upwards [projected h (.inl rfl),projected h (.inr rfl),
    (continuous_apply 0).continuousAt.eventually (eventually_ne_nhds h.off)]
    with y ha hb hu
  rw [barMD,pushed_eq (.inl rfl) hu ha,pushed_eq (.inr rfl) hu hb]

theorem spin_error (M : Lorentz) (E : Tetrad) (x : Vec) :
    screenSpin M E x - polarSpin x =
      conj (connectionField M E .Am x) - connectionField M E .Abar x := by
  apply Complex.ext <;>
    simp [screenSpin,polarSpin,connectionField,Entry.extract,Shell.deviations,onM,onBarM,
      Spin.coeff,Coefficients.A,rot,Polar.Am,Polar.Abar] <;> ring

end Vacuum.Geometry.Spin.Spherical.Round
