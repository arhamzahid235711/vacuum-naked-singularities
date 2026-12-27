module

public import Vacuum.Repair.Radial
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial Laplacian and flux identity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair

variable {f : ℝ → ℝ} {x : Space}

def radial (f : ℝ → ℝ) : Scalar := fun x => f ‖x‖

lemma diff_norm (hx : x ≠ 0) (i : Index) :
    diff i norm x = x i / ‖x‖ := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  unfold diff
  rw [h.fderiv]
  simp [axis, EuclideanSpace.inner_single_right]
  ring

lemma diff_radial (hf : DifferentiableAt ℝ f ‖x‖) (hx : x ≠ 0) (i : Index) :
    diff i (radial f) x = deriv f ‖x‖ / ‖x‖ * x i := by
  have hn : DifferentiableAt ℝ norm x :=
    (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have h := hf.hasDerivAt.comp_hasFDerivAt x hn.hasFDerivAt
  change fderiv ℝ (f ∘ norm) x (axis i) = _
  rw [h.fderiv]
  change deriv f ‖x‖ * diff i norm x = _
  rw [diff_norm hx i]
  ring

lemma diff_radial_mul (hf : DifferentiableAt ℝ f ‖x‖) (hx : x ≠ 0) (i : Index) :
    diff i (fun y => radial f y * y i) x =
      f ‖x‖ + deriv f ‖x‖ / ‖x‖ * (x i)^2 := by
  have hn : DifferentiableAt ℝ norm x :=
    (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hh : DifferentiableAt ℝ (radial f) x := hf.comp x hn
  have h := hh.hasFDerivAt.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Index) i).hasFDerivAt
  change fderiv ℝ (radial f * (⇑(EuclideanSpace.proj i : Space →L[ℝ] ℝ))) x (axis i) = _
  rw [h.fderiv]
  change f ‖x‖ * axis i i + x i * diff i (radial f) x = _
  rw [axis_eval, ite_eq_left rfl, diff_radial hf hx]
  ring

def slope (f : ℝ → ℝ) (r : ℝ) : ℝ := deriv f r / r

def radialLaplacian (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  3 * slope f r + deriv (slope f) r / r * r^2

lemma slope_differentiable (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (slope f) r := by
  have hd : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by norm_num; exact hf)
  exact ((hd.differentiable one_ne_zero r).div (differentiableAt_id) hr.ne')

lemma lap_radial (hf : ContDiff ℝ 2 f) (hx : x ≠ 0) :
    lap (radial f) x = radialLaplacian f ‖x‖ := by
  have hs := slope_differentiable hf (norm_pos_iff.mpr hx)
  have he (i : Index) : diff i (diff i (radial f)) x =
      slope f ‖x‖ + deriv (slope f) ‖x‖ / ‖x‖ * (x i)^2 := by
    have h : diff i (radial f) =ᶠ[𝓝 x] fun y => radial (slope f) y * y i := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact diff_radial (hf.differentiable (by norm_num) _) hy i
    rw [← diff_radial_mul hs hx i]
    unfold diff
    exact congrArg (fun T : Space →L[ℝ] ℝ => T (axis i)) h.fderiv_eq
  unfold lap radialLaplacian
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp [Index]

def flux (f : ℝ → ℝ) (r : ℝ) : ℝ := r^2 * deriv f r

lemma flux_regular (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (flux f) := by
  have hd : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by norm_num; exact hf)
  exact (contDiff_id.pow 2).mul hd

lemma flux_deriv (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    deriv (flux f) r = r^2 * radialLaplacian f r := by
  have he : flux f =ᶠ[𝓝 r] fun t => t^3 * slope f t := by
    filter_upwards [eventually_ne_nhds hr.ne'] with t ht
    unfold flux slope
    field_simp
  have h := ((hasDerivAt_id' r).pow 3).mul (slope_differentiable hf hr).hasDerivAt
  rw [he.deriv_eq]
  refine h.deriv.trans ?_
  unfold radialLaplacian
  norm_num
  field_simp

end Vacuum.Repair
