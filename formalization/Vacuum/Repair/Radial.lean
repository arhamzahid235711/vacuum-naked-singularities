module

public import Vacuum.Repair.Space
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating the singular homogeneous majorant

The constants are explicit, independent of the centre and of the core radius.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real
namespace Vacuum.Repair

@[simp] lemma finrank_space : Module.finrank ℝ Space = 3 := by
  simp [Space, Index]

theorem ball_volume (x : Space) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball x R) = R^3 * (π * 4 / 3) := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity)]

theorem polar (f : ℝ → ℝ) :
    (∫ x : Space, f ‖x‖) = 4 * π * ∫ t in Ioi (0:ℝ), t^2 * f t := by
  rw [integral_fun_norm_addHaar (volume : Measure Space) f, finrank_space,
    ball_volume 0 (by norm_num)]
  norm_num [nsmul_eq_mul]
  ring

theorem polar_ball (f : ℝ → ℝ) (R : ℝ) :
    (∫ x : Space in ball 0 R, f ‖x‖) = 4 * π * ∫ t in Ioo (0:ℝ) R, t^2 * f t := by
  rw [← integral_indicator measurableSet_ball]
  convert polar ((Iio R).indicator f) using 1
  · congr 1
    ext x
    simp [indicator]
  · rw [show Ioo (0:ℝ) R = Ioi 0 ∩ Iio R from rfl, ← setIntegral_indicator measurableSet_Iio]
    congr 2
    ext t
    by_cases ht : t < R <;> simp [indicator, ht]

variable {p d a r : ℝ}

lemma radial_term (p : ℝ) {t : ℝ} (ht : 0 < t) :
    t^2 * t^(-p) = t ^ ((2:ℝ) - p) := by
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_two]

theorem integrable_singular_ball (hp : p < 3) (hr : 0 < r) :
    IntegrableOn (fun x : Space => ‖x‖ ^ (-p)) (ball 0 r) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure Space) (f := fun t => t ^ (-p)),
    finrank_space]
  change IntegrableOn (fun t : ℝ => t^2 * t^(-p)) _
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2-p) hr).2
    (by linarith)).congr_fun ?_ measurableSet_Ioo
  intro t ht
  exact (radial_term p ht.1).symm

theorem singular_ball (hp : p < 3) (hr : 0 < r) :
    (∫ x : Space in ball 0 r, ‖x‖ ^ (-p)) = 4 * π / (3 - p) * r ^ (3 - p) := by
  rw [polar_ball (fun t => t^(-p)) r,
    setIntegral_congr_fun measurableSet_Ioo (g := fun t => t ^ ((2:ℝ)-p))
      (fun t ht => radial_term p ht.1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_rpow
      (Or.inl (by linarith)), show (2:ℝ)-p+1 = 3-p by ring,
    Real.zero_rpow (by linarith : (3:ℝ)-p ≠ 0)]
  ring

theorem continuous_radius (a : ℝ) : Continuous (radius a) := by
  unfold radius
  fun_prop

lemma radius_integrableOn_ball (ha : 0 < a) (p : ℝ) (x : Space) (R : ℝ) :
    IntegrableOn (fun y => radius a y ^ (-p)) (ball x R) := by
  have hc := (continuous_radius a).rpow_const (p := -p)
    (fun y => Or.inl (radius_pos ha y).ne')
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
    ball_subset_closedBall

lemma radius_ball_centre (ha : 0 < a) (hp : 0 ≤ p) (hp' : p < 3) (hr : 0 < r) :
    (∫ y in ball (0:Space) r, radius a y ^ (-p)) ≤ 4 * π / (3-p) * r ^ (3-p) := by
  rw [← singular_ball hp' hr]
  apply setIntegral_mono_on_ae (radius_integrableOn_ball ha p _ _) (integrable_singular_ball hp' hr)
    measurableSet_ball
  have hh : ∀ᵐ y : Space, y ≠ 0 := by simp [ae_iff]
  filter_upwards [hh] with y hy _
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) (norm_le_radius ha y) (by linarith)

def ballConstant (p : ℝ) : ℝ :=
  4 * π / (3-p) * (3:ℝ) ^ (3-p) + π * 4 / 3

theorem ballConstant_pos (hp : p < 3) : 0 < ballConstant p := by
  have : 0 < 3-p := by linarith
  unfold ballConstant
  positivity

theorem radius_ball (ha : 0 < a) (hp : 0 ≤ p) (hp' : p < 3) (hr : 0 < r) (x : Space) :
    (∫ y in ball x r, radius a y ^ (-p)) ≤ ballConstant p * r ^ (3-p) := by
  have hs : 0 < 3-p := by linarith
  by_cases hx : ‖x‖ ≤ 2*r
  · have hsub : ball x r ⊆ ball 0 (3*r) := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball, dist_zero_right]
      linarith [norm_sub_norm_le y x]
    calc
      _ ≤ ∫ y in ball (0:Space) (3*r), radius a y ^ (-p) :=
        setIntegral_mono_set (radius_integrableOn_ball ha p _ _)
          (.of_forall fun y => (Real.rpow_nonneg (radius_pos ha y).le _))
          (.of_forall hsub)
      _ ≤ _ := by
        apply (radius_ball_centre ha hp hp' (by positivity : 0 < 3*r)).trans
        rw [Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) hr.le, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∫ _ in ball x r, r ^ (-p) := by
      apply setIntegral_mono_on (radius_integrableOn_ball ha p _ _) _
        measurableSet_ball
      · intro y hy
        rw [mem_ball, dist_comm, dist_eq_norm] at hy
        exact Real.rpow_le_rpow_of_nonpos hr (by
          linarith [norm_sub_norm_le x y, norm_le_radius ha y] : r ≤ radius a y) (by linarith)
      · exact integrableOn_const (measure_ball_lt_top.ne)
    _ = π * 4 / 3 * r ^ (3-p) := by
      rw [setIntegral_const, smul_eq_mul, ball_volume x hr.le,
        show (3:ℝ)-p = (↑(3:ℕ) : ℝ) + -p by norm_num [sub_eq_add_neg],
        Real.rpow_add hr, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Vacuum.Repair
