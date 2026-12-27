module

public import Vacuum.Exterior.TracePositive
public import Vacuum.Geometry.OperatorCalculus

/-!
The incoming gradient and its Jacobi endomorphism in the physical chart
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

open ContinuousLinearMap

variable {M : Lorentz} {x : Vec}

def K (M : Lorentz) (x : Vec) := M.sharp x ((-2:ℝ) • coord 1)

theorem affine_pair (hx : x ∈ M.domain) (v : Vec) : M.g x (K M x) v = -2 * v 1 := by
  rw [K,M.lower_sharp hx,smul_apply,smul_eq_mul,coord_apply]

theorem regular (hx : x ∈ M.domain) : ContDiffAt ℝ 2 (K M) x :=
  (M.sharp_regular hx (M.regular _ hx)).clm_apply contDiffAt_const

theorem diff (hx : x ∈ M.domain) : DifferentiableAt ℝ (K M) x :=
  (regular hx).differentiableAt (by norm_num)

def shape (M : Lorentz) (x : Vec) : Operator :=
  fderiv ℝ (K M) x + (M.Γ x).flip (K M x)

theorem shape_apply (M : Lorentz) (x v : Vec) :
    shape M x v = M.cov id v (K M) x := by
  rw [Lorentz.cov,D_id,id_eq]
  rfl

theorem shape_regular (hx : x ∈ M.domain) :
    ContDiffAt ℝ 1 (shape M) x := by
  have h := regular hx
  apply Lorentz.regular_by_eval
  intro v
  exact (D_regular v h (by norm_num)).add
    (((M.Γ_c1 hx).clm_apply (contDiffAt_const (c := v))).clm_apply (h.of_le (by norm_num)))

theorem shape_diff (hx : x ∈ M.domain) : DifferentiableAt ℝ (shape M) x :=
  (shape_regular hx).differentiableAt one_ne_zero

theorem pair_shape (hx : x ∈ M.domain) (u v : Vec) :
    M.g x (shape M x u) v = 2 * M.Γ x u v 1 := by
  have he : M.pair id (K M) (fun _ => v) =ᶠ[𝓝 x] fun _ => -2 * v 1 :=
    (M.isOpen.eventually_mem hx).mono fun y hy => affine_pair hy _
  have hh := D_congr he u
  rw [M.D_pair (σ := id) hx differentiableAt_id (diff hx) (differentiableAt_const v),D_const] at hh
  simp only [Lorentz.pair,id_eq,Lorentz.cov,D_id,D_const,zero_add,affine_pair hx] at hh
  rw [shape_apply,Lorentz.cov,D_id,id_eq]
  linarith

theorem shape_symm (hx : x ∈ M.domain) (u v : Vec) :
    M.g x (shape M x u) v = M.g x u (shape M x v) := by
  rw [M.g_symm hx u,pair_shape hx,pair_shape hx,M.Γ_symm hx]


def Optical (M : Lorentz) : Prop := ∀ x ∈ M.domain, M.g x (K M x) (K M x) = 0

theorem geodesic (h : Optical M) (hx : x ∈ M.domain) : shape M x (K M x) = 0 := by
  apply M.g_ext hx
  intro v
  have he : M.pair id (K M) (K M) =ᶠ[𝓝 x] fun _ => 0 :=
    (M.isOpen.eventually_mem hx).mono h
  have hh := D_congr he v
  rw [M.D_pair (σ := id) hx differentiableAt_id (diff hx) (diff hx),D_const] at hh
  simp only [Lorentz.pair,id_eq,← shape_apply] at hh
  rw [M.g_symm hx _ (K M x)] at hh
  rw [shape_symm hx,map_zero,zero_apply]
  linarith

theorem variation (hx : x ∈ M.domain) (u v : Vec) :
    M.nablaOp (shape M) x u v - M.nablaOp (shape M) x v u = M.R x u v (K M x) := by
  have hh := M.cov_comm (σ := id) hx contDiffAt_id (regular hx) u v
  rw [D_id,D_id,id_eq] at hh
  have he (v : Vec) : M.cov id v (K M) = fun y => shape M y v :=
    funext fun y => (shape_apply _ _ _).symm
  rw [he,he,M.cov_apply (shape_diff hx) (differentiableAt_const v),
    M.cov_apply (shape_diff hx) (differentiableAt_const u)] at hh
  simpa only [Lorentz.cov,D_const,D_id,zero_add,id_eq,M.Γ_symm hx v u,add_sub_add_right_eq_sub]
    using hh

theorem riccati (h : Optical M) (hx : x ∈ M.domain) (v : Vec) :
    M.nablaOp (shape M) x (K M x) v =
      -(shape M x) (shape M x v) - M.R x v (K M x) (K M x) := by
  have he : (fun y => shape M y (K M y)) =ᶠ[𝓝 x] fun _ => 0 :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => geodesic h hy
  have hz := M.cov_congr (σ := id) v he
  rw [M.cov_apply (shape_diff hx) (diff hx),M.cov_zero,← shape_apply] at hz
  have hv := variation hx v (K M x)
  rw [eq_neg_of_add_eq_zero_left hz] at hv
  rw [← hv]
  abel

theorem ray (h : Optical M) (hv : M.IsVacuum) (hx : x ∈ M.domain) :
    D (K M x) (fun y => operatorTrace (shape M y)) x =
      -operatorTrace ((shape M x).comp (shape M x)) := by
  rw [← M.nablaOp_trace (shape_diff hx)]
  have hz := hv x hx (K M x) (K M x)
  simp only [operatorTrace,riccati h hx,Pi.sub_apply,Pi.neg_apply,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,ContinuousLinearMap.comp_apply]
  rw [← Lorentz.ric,hz,sub_zero]

end Incoming
end Vacuum.Exterior
