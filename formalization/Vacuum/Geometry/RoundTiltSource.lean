module

public import Vacuum.Geometry.RoundTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The flat frame (G8) acts on its incoming trace by precisely
the corresponding boost connection times that trace. Consequently
all terms linear in the uncorrected transverse tilt disappear
from the source of the incoming Codazzi system.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

abbrev Slopes := Slot → Vec → ℝ

def tiltSpeed (f : Vec → ℝ) (x : Vec) := factor x / shifted f x

def tiltDrift (f : Vec → ℝ) (z : Slopes) (i : Slot) (x : Vec) :=
  z i x - tiltSpeed f x * D (axis i) f x

/-- Only entries 2 and 3 are used. -/
def tiltScreen (f : Vec → ℝ) (z : Slopes) : Tetrad := fun i x =>
  tiltSpeed f x • axis i + tiltDrift f z i x • axis 0

def tiltBoost (f : Vec → ℝ) (z : Slopes) (x : Vec) : ℂ :=
  ↑(z 2 x / shifted f x) + I * ↑(z 3 x / shifted f x)

variable {x : Vec} {f : Vec → ℝ} {i : Slot} {z : Slopes} {M : Lorentz} {E : Tetrad}

theorem shifted_diff (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (shifted f) x := (radius_diff x).fun_sub h

theorem tiltTrace_diff (h : DifferentiableAt ℝ f x) (hp : 0 < shifted f x) :
    DifferentiableAt ℝ (tiltTrace f) x := by
  unfold tiltTrace
  simp only [div_eq_mul_inv]
  exact ofRealCLM.differentiableAt.comp x ((differentiableAt_const (-1 : ℝ)).fun_mul
    ((shifted_diff h).fun_inv hp.ne'))

theorem d_tiltTrace (h : DifferentiableAt ℝ f x) (hp : 0 < shifted f x) (a : Vec) :
    D a (tiltTrace f) x * shifted f x = -tiltTrace f x * ↑(D a (shifted f) x) := by
  have he : (fun y => tiltTrace f y * (shifted f y : ℂ)) =ᶠ[𝓝 x] fun _ => -1 := by
    filter_upwards [(shifted_diff h).continuousAt.eventually (lt_mem_nhds hp)] with y hy
    rw [tiltTrace,← ofReal_mul,div_mul_cancel₀ _ (show 0 < shifted f y from hy).ne']
    simp
  have hu : D a (fun y => (shifted f y:ℂ)) x = ↑(D a (shifted f) x) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x (shifted_diff h).hasFDerivAt).fderiv _
  have hd := D_congr he a
  have ht : DifferentiableAt ℝ (fun y => (shifted f y:ℂ)) x :=
    ofRealCLM.differentiableAt.comp x (shifted_diff h)
  rw [D_product (tiltTrace_diff h hp) ht,D_const] at hd
  rw [hu] at hd
  linear_combination hd

theorem tilt_derivative (z : Slopes) (hi : Horizontal i)
    (h : DifferentiableAt ℝ f x) (hu : D (axis 0) f x = 0) :
    D (tiltScreen f z i x) (shifted f) x = -z i x := by
  unfold shifted
  rw [D_sub _ (radius_diff x) h,D_radius]
  have he : D (tiltScreen f z i x) f x =
      tiltSpeed f x * D (axis i) f x + tiltDrift f z i x * D (axis 0) f x := by
    simp [tiltScreen,D,map_add,map_smul]
  rw [he,hu]
  rcases hi with rfl|rfl <;> simp [tiltScreen,tiltDrift]

theorem tilt_reference (z : Slopes) (h : DifferentiableAt ℝ f x)
    (hu : D (axis 0) f x = 0) (hp : 0 < shifted f x) :
    mD (tiltScreen f z) x (tiltTrace f) = tiltBoost f z x * tiltTrace f x := by
  have he (j : Slot) (hj : Horizontal j) :
      D (tiltScreen f z j x) (tiltTrace f) x = ↑(z j x / shifted f x) * tiltTrace f x := by
    have hh := d_tiltTrace h hp (tiltScreen f z j x)
    rw [tilt_derivative z hj h hu,ofReal_neg,neg_mul_neg] at hh
    rw [ofReal_div]
    field_simp [ofReal_ne_zero.mpr hp.ne']
    linear_combination hh
  rw [mD,he 2 (.inl rfl),he 3 (.inr rfl),tiltBoost]
  ring

theorem raw_raise {τ : Scalar} (hx : x ∈ region) (h : DifferentiableAt ℝ τ x) :
    raw 1 0 τ x = ↑(radius x) * mD field x τ := by
  let z := angles x
  have he : place (x 0) (x 1) z = x := by funext i; fin_cases i <;> rfl
  have hd : DifferentiableAt ℝ τ (place (x 0) (x 1) z) := he.symm ▸ h
  have ht : place (x 0) (x 1) z ∈ region := he.symm ▸ hx
  rw [← he,raw_cut _ _ hd,edth_raise,model_raise ht hd]

def incomingTerms (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  ↑(radius x) * (conj (boostPair M E x) * Bm M E x -
    boostPair M E x * deltaTrace M E f x -
    (boostPair M E x - tiltBoost f z x) * tiltTrace f x -
    W M E x 1 +
    mD (E - field) x (deltaTrace M E f) +
    mD (E - tiltScreen f z) x (tiltTrace f) -
    barMD (E - field) x (Bm M E) -
    2 * (screenSpin M E x - polarSpin x) * Bm M E x)

theorem tilt_split (z : Slopes) (ho : OpticalAt M E x) (hx : x ∈ region)
    (h : DifferentiableAt ℝ f x) (hu : D (axis 0) f x = 0) (hp : 0 < shifted f x) :
    deltaSource M E f x = incomingTerms M E f z x := by
  have hd : deltaTrace M E f =ᶠ[𝓝 x] fun y => shapeScalar M E 0 y - tiltTrace f y :=
    ho.optical_near.mono fun _ hy => congrArg (· - _) hy.scalarN_eq.symm
  have ht := tiltTrace_diff h hp
  have he : mD (E-field) x (deltaTrace M E f) =
      mD (E-field) x (shapeScalar M E 0) - mD (E-field) x (tiltTrace f) := by
    simp only [mD,D_congr hd,D_sub _ (ho.scalar_diff 0) ht]
    ring
  have hw : mD (E-tiltScreen f z) x (tiltTrace f) =
      mD (E-field) x (tiltTrace f) + mD field x (tiltTrace f) - tiltBoost f z x * tiltTrace f x := by
    rw [← tilt_reference z h hu hp]
    simp only [mD,Pi.sub_apply,D,map_sub]
    ring
  rw [deltaSource,Pi.add_apply,raw_raise hx ht,incomingTerms,he,hw,hd.self_of_nhds]
  simp only [rawSource,frameError,codazziLower,codazziW,orientation,ite_true,
    ofReal_one,shearN_eq]
  ring

theorem tilt_word (z : Slopes) (ho : OpticalAt M E x) (hx : x ∈ region)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ D (axis 0) f y = 0)
    (hp : 0 < shifted f x) (n : ℕ) :
    sumSq n (deltaSource M E f) x = sumSq n (incomingTerms M E f z) x := by
  apply sumSq_congr
  filter_upwards [ho.optical_near,region_open.eventually_mem hx,h,
    (shifted_diff h.self_of_nhds.1).continuousAt.eventually (lt_mem_nhds hp)] with y hy hr hh hv
  exact tilt_split z hy hr hh.1 hh.2 hv

end Vacuum.Geometry.Spin.Spherical.Round
