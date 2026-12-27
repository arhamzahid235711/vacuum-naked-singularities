module

public import Vacuum.Repair.Fundamental

/-!
# Cartesian dilation of scalar components
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair

variable {m : ℕ} {f g : Scalar} {t r : ℝ} {x : Space}

def dilate (t c : ℝ) (f : Scalar) : Scalar := fun x => c * f (t • x)

theorem diff_dilate (hf : Differentiable ℝ f) (t c : ℝ) (i : Index) :
    diff i (dilate t c f) = dilate t (c*t) (diff i f) := by
  funext x
  have h := (((hf (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)).const_mul c)
  unfold diff dilate
  erw [h.fderiv]
  simp [mul_assoc]

theorem jet_dilate (hf : ContDiff ℝ m f) (t c : ℝ) (w : Word) (hw : w.length ≤ m) :
    jet w (dilate t c f) = dilate t (c*t^w.length) (jet w f) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons] at hw
    rw [jet_cons, ih (by omega), diff_dilate (jet_differentiable hf _ hw)]
    simp [pow_succ, mul_assoc]

theorem dilate_smooth {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (t c : ℝ) :
    ContDiff ℝ n (dilate t c f) :=
  contDiff_const.mul (hf.comp (contDiff_const_smul t))

theorem inverse_norm (ht : 0 < t) (x : Space) : ‖t⁻¹ • x‖ = ‖x‖ / t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]

theorem lap_dilate (hf : ContDiff ℝ ∞ f) (t c : ℝ) :
    lap (dilate t c f) = dilate t (c*t*t) (lap f) := by
  funext x
  change (∑ i, diff i (diff i (dilate t c f)) x) = c*t*t * ∑ i, diff i (diff i f) (t • x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diff_dilate (hf.differentiable (by simp)),
    diff_dilate ((diff_smooth hf i).differentiable (by simp))]
  rfl

theorem dilate_dilate (t c s d : ℝ) (f : Scalar) :
    dilate t c (dilate s d f) = dilate (s*t) (c*d) f := by
  funext x
  simp [dilate, mul_smul, mul_assoc]

theorem dilate_sub (t c : ℝ) (f g : Scalar) :
    dilate t c (f-g) = dilate t c f - dilate t c g := by
  funext x
  simp [dilate, mul_sub]

theorem dilate_integral (ht : 0 < t) (c : ℝ) (f : Scalar) :
    (∫ x, dilate t⁻¹ c f x) = c * t^3 * ∫ x, f x := by
  unfold dilate
  rw [integral_const_mul, volume.integral_comp_inv_smul f t, finrank_space,
    abs_of_pos (by positivity), smul_eq_mul, mul_assoc]

def peak (f : Scalar) : ℝ := sSup (range (fun x => |f x|))

theorem peak_nonneg (hf : Continuous f) (hc : HasCompactSupport f) : 0 ≤ peak f := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact (abs_nonneg (f 0)).trans (le_csSup ⟨C,forall_mem_range.mpr hC⟩ (mem_range_self (0:Space)))

theorem peak_bound (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    |f x| ≤ peak f := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact le_csSup ⟨C,forall_mem_range.mpr hC⟩ (mem_range_self x)

end Vacuum.Repair
