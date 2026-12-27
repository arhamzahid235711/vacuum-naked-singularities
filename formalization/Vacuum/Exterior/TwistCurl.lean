module

public import Vacuum.Exterior.TwistStrain

/-!
The round curl in the prescribed marking
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

variable {b : Angular.One} {x : Label} {s : ℝ} {J : ℝ → Jet}

theorem dual (b : Angular.One) (x : Label) (i : Fin 2) :
    dualRound b x i = w x^2 * b x i := by
  rw [dualRound,Slice.round_form]
  fin_cases i <;> simp [FlatCone.basis]

theorem dual_d (hd : DifferentiableAt ℝ b x) (i j : Fin 2) :
    Angular.dv (dualRound b) i j x =
      w x ^ 2 * Front.jac b x i j - w x ^ 3 * x i * b x j := by
  have hh := ((w_smooth 1).pow 2).differentiable one_ne_zero x
  have hv : DifferentiableAt ℝ (fun z => b z j) x := (differentiableAt_pi.mp hd) _
  have he := D_smul (Angular.e i) hh hv
  simp only [smul_eq_mul,weight_derivative] at he
  simp only [Angular.dv,Angular.d,dual]
  rw [he]
  change _ + _ = _ * D (Angular.e i) (fun z => b z j) x - _
  fin_cases i <;> simp [dw,dot,Angular.e,FlatCone.basis] <;> ring

theorem curl_formula (hd : DifferentiableAt ℝ b x) :
    roundCurl b x = Front.jac b x 0 1 - Front.jac b x 1 0 -
      w x * (x 0*b x 1 - x 1*b x 0) := by
  have hw : FlatCone.den x / 4 = (w x)⁻¹ := by rw [den_eq,w,inv_div]
  rw [roundCurl,dual_d hd,dual_d hd,hw]
  have hp := w_pos x
  field_simp
  ring

theorem Velocity.curl (h : Velocity J) (hs : s^2 = 1) (x : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) :
    roundCurl (drift s J) x =
      -s * lap (lat s x) (J (lat s x)).h (J (lat s x)).dh := by
  rw [curl_formula hd,h.jacobian hs x hd,h.jacobian hs x hd,lap,radius_eq hs]
  simp only [variation,drift]
  generalize J (lat s x) = z
  have hw := w_id x
  unfold r2 at hw
  simp [Angular.e,FlatCone.basis,lat,dw,dot,r2]
  linear_combination -z.h * hw - 2*(2*w x - 1)*z.h * hs

theorem twist_curl (S : Seed) (εSR : ℝ) (x : Label) :
    roundCurl (S.twist εSR) x = S.d*εSR*
      (Zonal.seed S.a).A (Instability.height (skyChart north x)) := by
  have he : Instability.height (skyChart north x) = -lat 1 x := by
    simp [Instability.height,north_formula]
  rw [he,twist_drift,(seed_velocity S _ _).curl (by norm_num) x
    ((drift_regular S _ _ _ 1).differentiable one_ne_zero _)]
  simp [Zonal.seed,Zonal.smoothTwist,Zonal.Twist.A,lap,seedJet,S.cutoff.derivative_eq,
    Zonal.integrand,S.cutoff.beta_odd,S.cutoff.even,R]
  ring

end Latitude
end Vacuum.Exterior
