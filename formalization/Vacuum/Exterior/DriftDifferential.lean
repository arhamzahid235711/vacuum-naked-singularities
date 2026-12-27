module

public import Vacuum.Exterior.TracePositive

/-!
The Cartesian differential of the physical shift, including the axes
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

open Forward
variable {s : ℝ} {J : ℝ → Jet}

def variation (s : ℝ) (J : ℝ → Jet) (x v : Label) : Label :=
  let t := lat s x
  let dt := s * (2*dw x v)
  let z := J t
  ![-s*(z.dp * dt * x 0 + z.p * v 0) - (z.dh * dt * x 1 + z.h * v 1),
    -s*(z.dp * dt * x 1 + z.p * v 1) + (z.dh * dt * x 0 + z.h * v 0)]

theorem Velocity.variation_line (h : Velocity J) (hs : s^2 = 1) (x v : Label) :
    HasDerivAt (fun a => drift s J (move x v a)) (variation s J x v) 0 := by
  let t := fun a => lat s (move x v a)
  have hd : HasDerivAt t (s * (2*dw x v)) 0 :=
    (((derivative_w x v).const_mul 2).sub_const 1).const_mul s
  have ht : ∀ᶠ a in 𝓝 (0:ℝ), t a ∈ Icc (-1:ℝ) 1 :=
    Eventually.of_forall fun _ => lat_range hs _
  have hp := (h.hp (t 0) (lat_range hs _)).comp_hasDerivAt 0 hd ht
  have hh := (h.hh (t 0) (lat_range hs _)).comp_hasDerivAt 0 hd ht
  have hv (i : Fin 2) := hasDerivAt_pi.mp (move_deriv x v) i
  have h₀ := (((hp.fun_mul (hv 0)).const_mul (-s)).fun_sub (hh.fun_mul (hv 1)))
  have h₁ := (((hp.fun_mul (hv 1)).const_mul (-s)).fun_add (hh.fun_mul (hv 0)))
  simp only [t,move_zero,Function.comp_apply] at h₀ h₁
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [drift,variation,mul_assoc] using! h₀
  · simpa [drift,variation,mul_assoc] using! h₁

theorem Velocity.variation_eq (h : Velocity J) (hs : s^2 = 1) (x v : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) :
    fderiv ℝ (drift s J) x v = variation s J x v := by
  have he : HasFDerivAt (drift s J) (fderiv ℝ (drift s J) x) (move x v 0) := by
    rw [move_zero];exact hd.hasFDerivAt
  have hc := he.comp_hasDerivAt (0:ℝ) (move_deriv x v)
  exact hc.unique (h.variation_line hs x v)

theorem Velocity.jacobian (h : Velocity J) (hs : s^2 = 1) (x : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) (i j : Fin 2) :
    Front.jac (drift s J) x i j = variation s J x (Angular.e i) j := by
  rw [Change.jac_eq hd,Change.mat_apply,h.variation_eq hs x _ hd]

theorem radius_eq (hs : s^2 = 1) (x : Label) :
    R (lat s x) = w x^2 * r2 x := by
  rw [R,lat,mul_pow,hs]
  linear_combination -w x * w_id x

theorem Velocity.jac_trace (h : Velocity J) (hs : s^2 = 1) (x : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) :
    (Front.jac (drift s J) x).trace =
      -2*s*(J (lat s x)).p + R (lat s x)*(J (lat s x)).dp := by
  rw [Matrix.trace_fin_two,h.jacobian hs x hd,h.jacobian hs x hd,radius_eq hs]
  simp [variation,Angular.e,FlatCone.basis,r2,dw,dot]
  linear_combination w x ^ 2 * (J (lat s x)).dp * (x 0 ^ 2 + x 1 ^ 2) * hs

end Latitude
end Vacuum.Exterior
