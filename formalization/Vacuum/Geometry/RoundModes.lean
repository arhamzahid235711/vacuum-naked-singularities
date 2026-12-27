module

public import Vacuum.Geometry.RoundBoost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The full ordered list of infinitesimal similarities in the opposite
stereographic coordinates. The angular derivative of the phase
contributes to the diagonal of the lift.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

def counterpart (m : Mode) : Mode := ⟨m.dilation,opposite m.boost,opposite m.rotation⟩

theorem place_angles (x : Vec) : place (x 0) (x 1) (angles x) = x := by
  funext i
  fin_cases i <;> rfl

theorem change_apply (x : Vec) : changeChart x = place (x 0) (x 1) (invert (angles x)) := by
  conv_lhs => arg 1; rw [← place_angles x]
  rw [transition]

@[simp] theorem change_u (x : Vec) : changeChart x 0 = x 0 := by rw [change_apply]; rfl
@[simp] theorem change_v (x : Vec) : changeChart x 1 = x 1 := by rw [change_apply]; rfl
@[simp] theorem change_angles (x : Vec) : angles (changeChart x) = invert (angles x) := by
  rw [change_apply,angle_place]

@[simp] theorem change_radius (x : Vec) : radius (changeChart x) = radius x := by simp [radius]
@[simp] theorem change_slope (x : Vec) : slope (changeChart x) = slope x := by simp [slope]

variable (m : Mode) {x : Vec}

theorem mode_angular (x : Vec) : angles (m.vector x) =
    slope x • boostField m.boost (angles x) + flow m.rotation (angles x) := by
  funext i
  change (![_,_] : Point) i = _
  fin_cases i <;> simp [Mode.vector,Direction.grad₁,Direction.grad₂,Direction.numerator,
    boostField,flow,X,Y,weight,phase,factor,angles] <;> ring_nf
  simp

theorem mode_normal (x : Vec) (h : angles x ∈ punctured) :
    (opposite m.boost).harmonic (changeChart x) = m.boost.harmonic x := by
  rw [change_apply]
  exact invert_harmonic m.boost h

theorem chart_derivative (h : angles x ∈ punctured) (a : Vec) :
    D a changeChart x = axial a + injection (D (angles a) invert (angles x)) := by
  have ht := (invert_reg h 1).differentiableAt one_ne_zero
  have he : changeChart = fun y => axial y + (injection ∘ (invert ∘ angles)) y := rfl
  rw [he,D_add _ axial.differentiableAt (injection.differentiableAt.comp x
    (ht.comp x angles.differentiableAt)),D_comp _ injection.differentiableAt
      (ht.comp x angles.differentiableAt),D_comp _ ht angles.differentiableAt]
  simp only [D,ContinuousLinearMap.fderiv,Function.comp_apply]

theorem counterpart_vector (h : angles x ∈ punctured) :
    D (m.vector x) changeChart x = (counterpart m).vector (changeChart x) := by
  rw [chart_derivative h,mode_angular]
  have ha : ∀ a : Vec, axial a + injection (angles a) = a := by
    intro a
    change ![a 0,a 1,0,0] + place 0 0 (angles a) = _
    funext i
    fin_cases i <;> simp [place,angles]
  have he : axial (m.vector x) = axial ((counterpart m).vector (changeChart x)) := by
    change ![_,_,(0:ℝ),0] = ![_,_,(0:ℝ),0]
    simp [Mode.vector,counterpart,mode_normal m x h]
  refine Eq.trans ?_ (ha _)
  rw [he]
  apply congrArg fun v => axial ((counterpart m).vector (changeChart x)) + injection v
  rw [mode_angular,change_slope,change_angles]
  have hd : ∀ (s : ℝ) (a b : Point),
      D (s • a+b) invert (angles x) =
        s • D a invert (angles x) + D b invert (angles x) := by
    intros
    simp [D]
  rw [hd,invert_boostField _ h,invert_flow _ h]
  rfl

theorem counterpart_phase (h : angles x ∈ punctured) :
    D (m.vector x) changePhase x =
      I * (((counterpart m).spin (changeChart x)).p - ((m.spin x).p : ℂ)) * changePhase x := by
  change D _ (unit ∘ angles) _ = _
  rw [D_comp _ (unit_diff h) angles.differentiableAt]
  have hd : D (m.vector x) angles x = angles (m.vector x) := by
    rw [D,ContinuousLinearMap.fderiv]
  rw [hd,mode_angular]
  have ht : ∀ (s : ℝ) (a b : Point),
      D (s • a+b) unit (angles x) =
        (s:ℂ) * D a unit (angles x) + D b unit (angles x) := by
    intros
    simp [D,real_smul]
  rw [ht,unit_boostField _ h,unit_flow _ h]
  simp only [counterpart,Mode.spin,change_slope,ofReal_sub,ofReal_mul]
  rw [change_apply]
  change _ = I * ((slope x * (rate (opposite m.boost) (invert (angles x)) : ℂ) -
    phase (opposite m.rotation) (invert (angles x))) -
    (slope x * (rate m.boost (angles x) : ℂ) - phase m.rotation (angles x))) * unit (angles x)
  ring

theorem mode_B (x : Vec) : (m.spin x).B =
    (x 1 : ℂ) / radius x * boostFieldValue m.boost (angles x) := by
  apply Complex.ext <;>
    simp only [Mode.spin,Coefficients.B,boostFieldValue,mul_re,mul_im,div_ofReal_re,
      div_ofReal_im,ofReal_re,ofReal_im] <;>
    simp [boostField,X,Y,weight,phase,angles,complexCoord_eq,Direction.grad₁,Direction.grad₂,
      Direction.numerator,factor,div_eq_mul_inv] <;> ring

theorem mode_C (x : Vec) : (m.spin x).C =
    -(x 0 : ℂ) / radius x * conj (boostFieldValue m.boost (angles x)) := by
  apply Complex.ext <;>
    simp only [Mode.spin,Coefficients.C,boostFieldValue,mul_re,mul_im,div_ofReal_re,
      div_ofReal_im,conj_re,conj_im,ofReal_re,ofReal_im,neg_re,neg_im] <;>
    simp [boostField,X,Y,weight,phase,angles,complexCoord_eq,Direction.grad₁,Direction.grad₂,
      Direction.numerator,factor,div_eq_mul_inv] <;> ring

theorem counterpart_B (h : angles x ∈ punctured) :
    ((counterpart m).spin (changeChart x)).B = changePhase x * (m.spin x).B := by
  rw [mode_B,mode_B,change_v,change_radius,change_angles,counterpart,
    boostFieldValue_invert _ h,changePhase]
  ring

theorem counterpart_C (h : angles x ∈ punctured) :
    ((counterpart m).spin (changeChart x)).C = conj (changePhase x) * (m.spin x).C := by
  rw [mode_C,mode_C,change_u,change_radius,change_angles,counterpart,
    boostFieldValue_invert _ h,map_mul,changePhase]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
