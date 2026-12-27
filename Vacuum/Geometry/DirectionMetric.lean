module

public import Vacuum.Geometry.AffineConstraints
public import Vacuum.Geometry.VertexLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The vertex limits in a constant basis of a sky chart. The limiting matrix
Q is allowed to vary with the angle. This is needed for angular derivatives
in the comparison of marked data. In particular we do not use a single
constant frame which would make a curved sky metric Euclidean everywhere.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

theorem limit_det {I : Type*} {l : Filter I} {A : I → Screen} {B : Screen}
    (h : Tendsto A l (𝓝 B)) :
    Tendsto (fun t => (A t).det) l (𝓝 B.det) :=
  ((continuous_id (X := Screen) |>.matrix_det).tendsto B).comp h

theorem limit_trace {I : Type*} {l : Filter I} {A : I → Screen} {B : Screen}
    (h : Tendsto A l (𝓝 B)) :
    Tendsto (fun t => (A t).trace) l (𝓝 B.trace) :=
  ((continuous_id (X := Screen) |>.matrix_trace).tendsto B).comp h

namespace Launch

variable {M : Lorentz} (C : Launch M) {y : Label} (a : Fin 2 → Label)

/-- The metric of the initial sky, in the same constant coordinate basis
used on all the cuts. -/
def directionMetric (y : Label) : Screen :=
  fun i j => minkowski (D (a i) C.sky y) (D (a j) C.sky y)

def initialJacobi (y : Label) : Fin 2 → Vec :=
  fun i => C.E (D (a i) C.sky y)

theorem directionMetric_eq (y : Label) :
    C.directionMetric a y = M.gram C.o (C.initialJacobi a y) :=
  Matrix.ext fun _ _ => (C.ortho _ _).symm

theorem gamma_ratio (hy : y ∈ C.U) :
    Tendsto (fun s => (s^2)⁻¹ • C.gamma a (s,y)) (𝓝[>] 0) (𝓝 (C.directionMetric a y)) := by
  apply screen_limit
  intro i j
  have hg := (M.g_diff (C.vertex_in hy)).continuousAt.tendsto.comp (C.position_limit hy)
  have h := tendsto_apply (tendsto_apply hg (C.J_ratio hy (a i))) (C.J_ratio hy (a j))
  rw [C.ortho] at h
  apply h.congr'
  filter_upwards with s
  rw [map_smul, map_smul, smul_apply, smul_smul, ← sq, ← inv_pow]
  rfl

theorem direct_ratio (hy : y ∈ C.U) :
    Tendsto (fun s => s⁻¹ • C.direct a (s,y)) (𝓝[>] 0) (𝓝 (C.directionMetric a y)) := by
  apply screen_limit
  intro i j
  have hg := (M.g_diff (C.vertex_in hy)).continuousAt.tendsto.comp (C.position_limit hy)
  have h := tendsto_apply (tendsto_apply hg (C.J_ratio hy (a i))) (C.cov_J_limit hy (a j))
  rw [C.ortho] at h
  apply h.congr'
  filter_upwards with s
  rw [map_smul, smul_apply]
  rfl

theorem area_ratio_sky (hy : y ∈ C.U) :
    Tendsto (fun s => area (C.gamma a (s,y)) / s)
      (𝓝[>] 0) (𝓝 (area (C.directionMetric a y))) :=
  (limit_det (C.gamma_ratio a hy)).sqrt.sqrt.congr'
    (eventually_mem_nhdsWithin.mono fun _ hs => area_rescale _ hs)

variable {a}

theorem regular_sky (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), C.RegularCut a (s,y) := by
  filter_upwards [(limit_det (C.gamma_ratio a hy)).eventually_const_lt hq,
    eventually_mem_nhdsWithin,
    (eventually_lt_nhds C.duration).filter_mono nhdsWithin_le_nhds] with t ht ht0 htT
  rw [Matrix.det_smul] at ht
  exact ⟨⟨ht0,htT⟩,hy,pos_of_mul_pos_right ht (by positivity)⟩

theorem raised_ratio {F : ℝ → Screen} {A : Screen} (hy : y ∈ C.U)
    (hq : 0 < (C.directionMetric a y).det)
    (hf : Tendsto (fun s => s⁻¹ • F s) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun s => s • mixed (C.gamma a (s,y)) (F s))
      (𝓝[>] 0) (𝓝 (mixed (C.directionMetric a y) A)) := by
  have h := (limit_inv (C.gamma_ratio a hy) hq.ne').mul hf
  apply h.congr'
  filter_upwards [C.regular_sky hy hq] with s hs
  have e : s⁻¹ = (s^2)⁻¹ * s := by have := hs.1.1.ne'; field_simp
  rw [e, ← smul_smul]
  exact (mixed_rescale hs.2.2.ne' (s • F s)
    (inv_ne_zero (pow_ne_zero 2 hs.1.1.ne'))).trans (Matrix.mul_smul _ _ _)

theorem expansion_limit (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    Tendsto (fun s => s * C.expansion a (s,y)) (𝓝[>] 0) (𝓝 2) := by
  have h := C.raised_ratio hy hq (F := fun s => C.direct a (s,y)) (C.direct_ratio a hy)
  rw [mixed, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hq.ne')] at h
  simpa only [Matrix.trace_smul, smul_eq_mul, expansion,
    show (1:Screen).trace = 2 by simp] using limit_trace h

theorem slope_limit_sky (hy : y ∈ C.U) (hq : 0 < (C.directionMetric a y).det) :
    Tendsto (deriv (area ∘ C.metric a y)) (𝓝[>] 0) (𝓝 (area (C.directionMetric a y))) := by
  have h := ((C.expansion_limit hy hq).div_const 2).mul (C.area_ratio_sky a hy)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0), one_mul] at h
  apply h.congr'
  filter_upwards [C.regular_sky hy hq] with t ht
  have hd := area_rate (ht.cut.metric_deriv (ray_deriv y t)) ht.2.2
  change HasDerivAt (area ∘ C.metric a y)
    (C.expansion a (t,y) / 2 * area (C.gamma a (t,y))) t at hd
  rw [hd.deriv]
  have := ht.1.1.ne'
  field_simp

end Launch
end Vacuum.Geometry
