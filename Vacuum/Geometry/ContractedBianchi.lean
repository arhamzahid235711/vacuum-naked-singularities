module

public import Vacuum.Geometry.Bianchi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
Contraction of the differential Bianchi identity in a coordinate chart.
The divergence uses the coordinate trace, with no orthogonal frame assumed.
The differentiated Ricci equation comes from a neighborhood of vacuum.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

theorem D_sum {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : P} {F : ι → P → V} {u : Finset ι} (a : P)
    (h : ∀ i ∈ u, DifferentiableAt ℝ (F i) x) :
    D a (fun y => ∑ i ∈ u, F i y) x = ∑ i ∈ u, D a (F i) x := by
  simp [D, fderiv_fun_sum h]

theorem D_component {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P} {F : P → Vec} (a : P) (i : Fin 4)
    (h : DifferentiableAt ℝ F x) :
    D a (fun y => F y i) x = D a F x i := by
  change D a (coord i ∘ F) x = _
  rw [D_comp a (coord i).differentiableAt h, D, (coord i).hasFDerivAt.fderiv]
  rfl

theorem trace_product (A B : Vec →ₗ[ℝ] Vec) :
    ∑ i, A (B (axis i)) i = ∑ i, B (A (axis i)) i := by
  have h (F G : Vec →ₗ[ℝ] Vec) (i : Fin 4) :
      F (G (axis i)) i = ∑ j, G (axis i) j * F (axis j) i := by
    conv_lhs => rw [← vec_expand (G (axis i)), map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [h A B, h B A]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

namespace Lorentz

variable (M : Lorentz) {x : Vec}

theorem R_diff (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (a b c : Vec) :
    DifferentiableAt ℝ (fun y => M.R y a b c) x := by
  have h (v : Vec) := (M.Γ_diff hx).clm_apply (differentiableAt_const v)
  have j (v : Vec) := (h v).clm_apply (differentiableAt_const c)
  have d (v w : Vec) := ((D_diff v (M.Γ_c2 hx h₃)).clm_apply
    (differentiableAt_const w)).clm_apply (differentiableAt_const c)
  exact (((d a b).fun_sub (d b a)).fun_add ((h a).clm_apply (j b))).fun_sub
    ((h b).clm_apply (j a))

theorem D_ric (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (a b c : Vec) :
    D a (fun y => M.ric y b c) x = ∑ i, D a (fun y => M.R y (axis i) b c) x i := by
  have h (i : Fin 4) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => M.R y (axis i) b c i) x :=
    (coord i).differentiableAt.comp x (M.R_diff hx h₃ (axis i) b c)
  unfold ric
  rw [D_sum a h]
  exact Finset.sum_congr rfl fun i _ => D_component a i (M.R_diff hx h₃ (axis i) b c)

theorem nablaR_skew (x a b c d : Vec) :
    M.nablaR x a b c d = -M.nablaR x a c b d := by
  have h : (fun y => M.R y b c d) = fun y => -M.R y c b d :=
    funext fun y => M.R_skew y b c d
  unfold nablaR D
  rw [h, fderiv_fun_neg, M.R_skew x b c d, map_neg, M.R_skew x (M.Γ x a b) c d,
    M.R_skew x b (M.Γ x a c) d, M.R_skew x b c (M.Γ x a d)]
  simp only [neg_apply]
  abel

/-- Covariant derivative of the Ricci tensor in constant directions. -/
def nablaRic (x a b c : Vec) : ℝ :=
  D a (fun y => M.ric y b c) x - M.ric x (M.Γ x a b) c - M.ric x b (M.Γ x a c)

/-- Contracting after taking the derivative includes a trace commutator
which vanishes without assuming the frame is parallel. -/
theorem trace_nablaR (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (a b c : Vec) :
    ∑ i, M.nablaR x a (axis i) b c i = M.nablaRic x a b c := by
  have ht : ∑ i, M.Γ x a (M.R x (axis i) b c) i =
      ∑ i, M.R x (M.Γ x a (axis i)) b c i :=
    trace_product (M.Γ x a).toLinearMap (M.REnd x b c)
  rw [nablaRic, M.D_ric hx h₃]
  simp only [nablaR, Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ht, add_sub_cancel_right, ric]

def divR (x b c d : Vec) : ℝ :=
  ∑ i, M.nablaR x (axis i) b c d i

/-- First contraction of the differential Bianchi identity. -/
theorem contracted_bianchi (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (b c d : Vec) :
    M.divR x b c d = M.nablaRic x b c d - M.nablaRic x c b d := by
  rw [← M.trace_nablaR hx h₃, ← M.trace_nablaR hx h₃, ← Finset.sum_sub_distrib, divR]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (M.second_bianchi hx h₃ (axis i) b c d) i
  rw [M.nablaR_skew x b c (axis i)] at h
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h
  linear_combination h

theorem nablaRic_zero (hv : M.IsVacuum) (hx : x ∈ M.domain) (a b c : Vec) :
    M.nablaRic x a b c = 0 := by
  have h : (fun y => M.ric y b c) =ᶠ[𝓝 x] fun _ => 0 :=
    (M.isOpen.eventually_mem hx).mono fun y hy => hv y hy b c
  rw [nablaRic, D_congr h, D_const, hv x hx, hv x hx, sub_zero, sub_zero]

/-- Spacetime curvature is divergence free in a classical vacuum chart. -/
theorem vacuum_divergence (hv : M.IsVacuum) (hx : x ∈ M.domain)
    (h₃ : ContDiffAt ℝ 3 M.g x) (b c d : Vec) : M.divR x b c d = 0 := by
  rw [M.contracted_bianchi hx h₃, M.nablaRic_zero hv hx, M.nablaRic_zero hv hx, sub_zero]

end Lorentz
end Vacuum.Geometry
