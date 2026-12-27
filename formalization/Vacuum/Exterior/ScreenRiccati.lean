module

public import Vacuum.Exterior.AffineGradient

/-!
Projection of the affine Riccati equation to the physical screen
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

variable {M : Lorentz} {x : Vec} {J : Fin 2 → Vec}

def matrix (M : Lorentz) (x : Vec) (J : Fin 2 → Vec) (T : Operator) : Screen :=
  fun i j => M.screenDual x J i (T (J j))

def second (M : Lorentz) (x : Vec) (J : Fin 2 → Vec) : Screen :=
  fun i j => M.g x (J i) (shape M x (J j))

theorem shape_matrix (M : Lorentz) (x : Vec) (J : Fin 2 → Vec) :
    matrix M x J (shape M x) = (M.gram x J)⁻¹ * second M x J := by
  ext i j
  rw [matrix,M.screenDual_apply]
  rfl

theorem trace (h : M.IsScreen x (K M x) J) {T : Operator} (ht : T (K M x) = 0)
    (ho : ∀ v, M.g x (K M x) (T v) = 0) :
    operatorTrace T = (matrix M x J T).trace := by
  obtain ⟨N,hN⟩ := h.partner
  have he := h.trace hN T.toLinearMap
  change operatorTrace T = -M.g x N (T (K M x)) / 2 - M.g x (K M x) (T N) / 2 +
    (matrix M x J T).trace at he
  simpa only [ht,ho,map_zero,neg_zero,zero_div,sub_zero,zero_add] using he

theorem normal (h : Optical M) (hx : x ∈ M.domain) (v : Vec) :
    M.g x (K M x) (shape M x v) = 0 := by
  rw [← shape_symm hx,geodesic h hx,map_zero];rfl

theorem matrix_product (h : M.IsScreen x (K M x) J) (g : Optical M) :
    matrix M x J ((shape M x).comp (shape M x)) =
      matrix M x J (shape M x) * matrix M x J (shape M x) := by
  obtain ⟨N,hN⟩ := h.partner
  have ha (v : Vec) :
      shape M x (shape M x v) = shape M x (M.project x J (shape M x v)) := by
    have he := congrArg (shape M x) (h.expand hN (shape M x v))
    simpa [map_add,geodesic g h.at_point,normal g h.at_point] using he
  ext i j
  simp only [matrix,Matrix.mul_apply,ContinuousLinearMap.comp_apply,ha,
    Lorentz.project,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem expansion (h : M.IsScreen x (K M x) J) (g : Optical M) :
    operatorTrace (shape M x) = ((M.gram x J)⁻¹ * second M x J).trace := by
  rw [trace h (geodesic g h.at_point) (normal g h.at_point),shape_matrix]

theorem projected_ray (h : M.IsScreen x (K M x) J) (g : Optical M) (hv : M.IsVacuum) :
    D (K M x) (fun y => operatorTrace (shape M y)) x =
      -(((M.gram x J)⁻¹ * second M x J)^2).trace := by
  rw [ray g hv h.at_point,trace h (T := (shape M x).comp (shape M x)) (by simp [geodesic g h.at_point])
    (fun _ => normal g h.at_point _),matrix_product h g,shape_matrix,pow_two]

end Incoming
end Vacuum.Exterior
