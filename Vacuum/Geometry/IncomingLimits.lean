module

public import Vacuum.Geometry.NormalLimits
import Mathlib.Tactic.Ring

/-!
Initial data for the transverse constraints directly from a C³ launch.
The comparison only needs the little-o error in the leading incoming
form, so no higher-order expansion in normal coordinates is used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Launch

open Set Filter
open scoped Topology

variable {M : Lorentz} (C : Launch M) {y : Label} {a : Fin 2 → Label}

def angularHess (b c : Label) : Pars → Vec := M.cov C.σ (angular b) (C.J c)

theorem hess_diff_zero (hy : y ∈ C.U) (b c : Pars) :
    DifferentiableAt ℝ (M.cov C.σ b (D c C.σ)) (0,y) := by
  have h := C.regular 0 (left_mem_Ico.mpr C.duration) y hy
  exact M.cov_diff (C.inside 0 (left_mem_Ico.mpr C.duration) y hy)
    (h.of_le (by norm_num)) (D_regular c h (by norm_num)) b

theorem angularHess_zero (hy : y ∈ C.U) (b c : Label) :
    C.angularHess b c (0,y) = 0 := by
  have hz : C.J c ∘ slice 0 =ᶠ[𝓝 y] fun _ => 0 :=
    (C.open_labels.eventually_mem hy).mono fun _ hz => C.J_zero hz c
  have h := D_congr hz b
  rw [D_comp (f := slice 0) (g := C.J c) b (C.D_diff (left_mem_Ico.mpr C.duration) hy (angular c))
    (slice_diff 0 y), D_slice, D_const] at h
  change D (angular b) (C.J c) (0,y) = 0 at h
  rw [angularHess, Lorentz.cov, C.J_zero hy, map_zero, add_zero, h]

theorem variation_zero (hy : y ∈ C.U) (c : Label) :
    M.cov C.σ radial (C.J c) (0,y) = C.E (D c C.sky y) := by
  rw [Lorentz.cov, C.J_zero hy, map_zero, add_zero, C.J_first hy]

/-- The Jacobi commutator at zero has a zero curvature term because the
two angular first derivatives vanish. -/
theorem angularHess_velocity (hy : y ∈ C.U) (b c : Label) :
    D radial (C.angularHess b c) (0,y) =
      D (angular b) (M.cov C.σ radial (C.J c)) (0,y) := by
  have h := C.regular 0 (left_mem_Ico.mpr C.duration) y hy
  have e := M.cov_comm (C.inside 0 (left_mem_Ico.mpr C.duration) y hy)
    (h.of_le (by norm_num)) (D_regular (angular c) h (by norm_num)) radial (angular b)
  change M.cov C.σ radial (C.angularHess b c) (0,y) -
    M.cov C.σ (angular b) (M.cov C.σ radial (C.J c)) (0,y) =
    M.R _ _ (C.J b (0,y)) (C.J c (0,y)) at e
  have hz (x v : Vec) : M.R x v 0 0 = 0 := by simp [Lorentz.R, D]
  rw [C.J_zero hy, C.J_zero hy, hz] at e
  have e' := sub_eq_zero.mp e
  rw [Lorentz.cov, Lorentz.cov, C.angularHess_zero hy, map_zero, add_zero,
    show D (angular b) C.σ (0,y) = 0 from C.J_zero hy b, map_zero, zero_apply, add_zero] at e'
  exact e'

theorem angularHess_temporal (hy : y ∈ C.U) (b c : Label) :
    M.g C.o (C.E (axis 0)) (D radial (C.angularHess b c) (0,y)) = 0 := by
  let L := M.g C.o (C.E (axis 0))
  let X := M.cov C.σ radial (C.J c)
  have hz : L ∘ (X ∘ slice 0) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [C.open_labels.eventually_mem hy] with z hz
    change M.g C.o (C.E (axis 0)) (M.cov C.σ radial (C.J c) (0,z)) = 0
    rw [C.variation_zero hz c, C.ortho, minkowski_symm, minkowski_axis,
      C.sky_time_deriv hz c, mul_zero]
  have hd : DifferentiableAt ℝ X (slice 0 y) := C.hess_diff_zero hy radial (angular c)
  have e := D_congr hz b
  rw [D_comp b L.differentiableAt (hd.comp y (slice_diff 0 y)),
    D_comp b hd (slice_diff 0 y), D_slice, D_const, D, L.hasFDerivAt.fderiv] at e
  rw [C.angularHess_velocity hy]
  exact e

theorem angularHess_ratio (hy : y ∈ C.U) (b c : Label) :
    Tendsto (fun t => t⁻¹ • C.angularHess b c (t,y)) (𝓝[>] 0)
      (𝓝 (D radial (C.angularHess b c) (0,y))) := by
  have hd : HasDerivAt (C.angularHess b c ∘ ray y)
      (D radial (C.angularHess b c) (0,y)) 0 :=
    (C.hess_diff_zero hy (angular b) (angular c)).hasFDerivAt.comp_hasDerivAt
      (f := ray y) 0 (ray_deriv y 0)
  apply (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).congr'
  filter_upwards with t
  rw [slope_def_module]
  simp [ray, C.angularHess_zero hy]

theorem conjugate_plus_direct_limit (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    Tendsto (fun t => t⁻¹ • (C.conjugateForm a (t,y) + C.direct a (t,y)))
      (𝓝[>] 0) (𝓝 0) := by
  apply screen_limit
  intro i j
  have hg := (M.g_diff (C.vertex_in hy)).continuousAt.tendsto.comp (C.position_limit hy)
  have h := (tendsto_apply (tendsto_apply hg
    ((C.otherNormal_limit hy hq).add (C.velocity_limit hy))) (C.angularHess_ratio hy (a i) (a j))).neg
  rw [initialOther, map_sub, sub_add_cancel, map_smul, map_smul, smul_apply,
    C.angularHess_temporal hy, smul_zero, neg_zero] at h
  apply h.congr'
  filter_upwards [C.regular_sky hy hq] with t ht
  have e := ht.cut.hess_K i j
  change M.g (C.σ (t,y)) (C.angularHess (a i) (a j) (t,y)) (C.K (t,y)) =
    -C.direct a (t,y) i j at e
  change -M.g (C.σ (t,y)) (C.otherNormal a (t,y) + C.K (t,y)) _ =
    t⁻¹ * (-M.g (C.σ (t,y)) (C.otherNormal a (t,y)) (C.angularHess (a i) (a j) (t,y)) +
      C.direct a (t,y) i j)
  rw [map_smul, map_add, add_apply, M.g_symm ht.cut.inside (C.K (t,y)), e, smul_eq_mul]
  ring

/-- In arbitrary constant coordinates B(t)/t tends to −Q. -/
theorem conjugateForm_ratio (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    Tendsto (fun t => t⁻¹ • C.conjugateForm a (t,y))
      (𝓝[>] 0) (𝓝 (-C.directionMetric a y)) := by
  have h := (C.conjugate_plus_direct_limit hy hq).sub (C.direct_ratio a hy)
  simpa only [smul_add, add_sub_cancel_right, zero_sub] using h

theorem otherExpansion_limit (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    Tendsto (fun t => t * C.otherExpansion a (t,y)) (𝓝[>] 0) (𝓝 (-2)) := by
  have h := C.raised_ratio hy hq (F := fun t => C.conjugateForm a (t,y))
    (C.conjugateForm_ratio hy hq)
  rw [mixed, mul_neg, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hq.ne')] at h
  simpa only [Matrix.trace_smul, smul_eq_mul, otherExpansion, Matrix.trace_neg,
    show (1:Screen).trace = 2 by simp] using limit_trace h

end Vacuum.Geometry.Launch
