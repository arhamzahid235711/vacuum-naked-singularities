module

public import Vacuum.Exterior.IsothermalDrift

/-!
The two components of the axial shear and their invariant square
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

variable {a : Label → ℝ} {s : ℝ} {J : ℝ → Jet} {x : Label}

def strain (g : Angular.Two) (b : Angular.One) :=
  Angular.contract g (Angular.deformation g b) (Angular.deformation g b)

def planar (u : Screen) := (u 0 0 - u 1 1)^2 + (u 0 1 + u 1 0)^2

theorem metric_strain (ha : ∀ y, 0 < a y) (hd : DifferentiableAt ℝ a x)
    (b : Angular.One) :
    strain (metric a) b x = 2 * planar (Front.jac b x) := by
  have hn := (ha x).ne'
  rw [strain,Angular.contract]
  simp only [metric_inverse (ha x),metric_deformation ha hd,Fin.sum_univ_two]
  generalize Front.jac b x = u
  simp [flatShear,Matrix.trace_fin_two,planar]
  field_simp
  ring

theorem Velocity.planar_eq (h : Velocity J) (hs : s^2 = 1) (x : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) :
    planar (Front.jac (drift s J) x) = (R (lat s x))^2 *
      ((J (lat s x)).dp ^ 2 + (J (lat s x)).dh ^ 2) := by
  rw [planar,radius_eq hs]
  simp only [h.jacobian hs x hd]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    simp [variation,Angular.e,FlatCone.basis,r2,dw,dot] <;> ring

/-- A constant rotational component leaves the right hand side unchanged.
No vanishing of the degree-one part of the curl is needed. -/
theorem Velocity.strain (h : Velocity J) (hs : s^2 = 1) (x : Label)
    (hd : DifferentiableAt ℝ (drift s J) x) (ha : ∀ y, 0 < a y)
    (ha' : DifferentiableAt ℝ a x) :
    Latitude.strain (metric a) (drift s J) x = 2 * R (lat s x)^2 *
      ((J (lat s x)).dp ^ 2 + (J (lat s x)).dh ^ 2) := by
  rw [metric_strain ha ha',h.planar_eq hs x hd,mul_assoc]

end Latitude
end Vacuum.Exterior
