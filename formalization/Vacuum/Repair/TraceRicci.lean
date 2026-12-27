module

public import Vacuum.Repair.Reduced

/-!
# Coordinate raising, contractions of curvature, and symmetry of Ricci
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def invg (M : Lorentz) (x : Vec) (i j : Four) := M.sharp x (coord j) i

def ge (M : Lorentz) (i j : Four) (x : Vec) := M.g x (unit4 i) (unit4 j)
def lc (M : Lorentz) (l i j : Four) (x : Vec) :=
  M.g x (M.Γ x (unit4 i) (unit4 j)) (unit4 l)
def ricc (M : Lorentz) (i j : Four) (x : Vec) := M.ric x (unit4 i) (unit4 j)

variable {M : Lorentz} {x : Vec}

lemma invg_symm (hx : x ∈ M.domain) (i j : Four) : invg M x i j = invg M x j i := by
  have he := M.g_symm hx (M.sharp x (coord i)) (M.sharp x (coord j))
  rw [M.lower_sharp hx,M.lower_sharp hx] at he
  exact he

lemma raise_index (hx : x ∈ M.domain) (i : Four) (v : Vec) :
    ∑ j, invg M x i j * M.g x v (unit4 j) = v i := by
  have h : M.g x v (M.sharp x (coord i)) = v i := by
    rw [M.g_symm hx,M.lower_sharp hx]
    rfl
  conv_rhs => rw [← h,← vec_expand (M.sharp x (coord i)),map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [invg_symm hx,map_smul,smul_eq_mul]
    rfl

lemma metric_expand (hx : x ∈ M.domain) (u v : Vec) :
    M.g x u v = ∑ i, ∑ j, invg M x i j *
      (M.g x u (unit4 i) * M.g x v (unit4 j)) := by
  conv_lhs => rw [← vec_expand v,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,← raise_index hx i v,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by unfold unit4; ring

lemma trace_ricci (hx : x ∈ M.domain) (u v : Vec) :
    M.ric x u v = ∑ i, ∑ j, invg M x i j * M.rm x (unit4 i) u (unit4 j) v :=
  Finset.sum_congr rfl fun _ _ => (raise_index hx _ _).symm

lemma ricci_symm (hx : x ∈ M.domain) (u v : Vec) : M.ric x u v = M.ric x v u := by
  rw [trace_ricci hx,trace_ricci hx,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [invg_symm hx,M.rm_exchange hx]

lemma ricci_expand (M : Lorentz) (x u v : Vec) :
    M.ric x u v = ∑ i, u i * M.ric x (unit4 i) v := by
  let L : Vec →ₗ[ℝ] ℝ :=
    { toFun := fun w => M.ric x w v
      map_add' := fun w z => by
        simp [Lorentz.ric,M.R_add_mid,Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp [Lorentz.ric,M.R_smul_mid,Finset.mul_sum] }
  change L u = _
  conv_lhs => rw [← vec_expand u,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

lemma vacuum_of_components (h : ∀ x ∈ M.domain, ∀ i j, ricc M i j x = 0) : M.IsVacuum := by
  intro x hx u v
  rw [ricci_expand]
  apply Finset.sum_eq_zero
  intro i _
  rw [ricci_symm hx,ricci_expand]
  have hh (j) : M.ric x (unit4 j) (unit4 i) = 0 := h x hx j i
  simp only [hh,mul_zero,Finset.sum_const_zero]

lemma cov_ricci_symm (hx : x ∈ M.domain) (a u v : Vec) :
    M.nablaRic x a u v = M.nablaRic x a v u := by
  have he : (fun y => M.ric y u v) =ᶠ[𝓝 x] fun y => M.ric y v u :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => ricci_symm hy u v
  unfold Lorentz.nablaRic
  rw [D_congr he,ricci_symm hx (M.Γ x a u),ricci_symm hx u]
  ring

end Einstein
end Vacuum.Repair
