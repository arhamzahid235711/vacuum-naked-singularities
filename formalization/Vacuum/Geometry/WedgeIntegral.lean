module

public import Vacuum.Geometry.WedgeMap
import Mathlib.MeasureTheory.Function.Jacobian

/-!
The ordinary and integrable change of variables on a signed
optical wedge. The angular and v variables are preserved. The map
need only be injective away from the two v-end faces, whose
images are themselves Lebesgue null. This admits a triangular
piece closing at u=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Wedge

open Set MeasureTheory Filter

def middle (a b : Vec) := Icc a b ∩ {x | x 1 ∈ Ioo (a 1) (b 1)}

variable {a b : Vec} {r : Wedge} {x : Vec}

theorem middle_measurable (a b : Vec) : MeasurableSet (middle a b) :=
  measurableSet_Icc.inter ((continuous_apply 1).measurable measurableSet_Ioo)

theorem away (i : Fin 4) (t : ℝ) : ∀ᵐ x : Vec, x i ≠ t := by
  rw [volume_pi]
  exact Measure.ae_eval_ne _ _ _

theorem middle_eq (a b : Vec) : Icc a b =ᵐ[volume] middle a b := by
  filter_upwards [away 1 (a 1),away 1 (b 1)] with x ha hb
  exact ⟨fun hx => ⟨hx,lt_of_le_of_ne (hx.1 1) ha.symm,
    lt_of_le_of_ne (hx.2 1) hb⟩,fun hx => hx.1⟩

theorem strip_eq (r : Wedge) (a b : Vec) :
    r.strip a b =ᵐ[volume] r.map '' middle a b := by
  filter_upwards [away 1 (a 1),away 1 (b 1)] with x ha hb
  refine ⟨?_,fun hx => ?_⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,⟨hy,lt_of_le_of_ne (hy.1 1) ha.symm,lt_of_le_of_ne (hy.2 1) hb⟩,rfl⟩
  · rcases hx with ⟨y,hy,rfl⟩
    exact ⟨y,hy.1,rfl⟩

theorem Range.pos (h : r.Range a b) (hx : x ∈ middle a b) : 0 < r.width x :=
  h.positive (x 1) hx.2

theorem Range.injection (h : r.Range a b) : InjOn r.map (middle a b) :=
  fun _ hx _ _ => r.injective (h.pos hx)

theorem Range.jacobian (h : r.Range a b) (f : Vec → ℝ) :
    EqOn (fun x => |(fderiv ℝ r.map x).det| • f (r.map x))
      (fun x => r.width x * f (r.map x)) (middle a b) :=
  fun _ hx => by simp only [r.map_det,abs_of_pos (h.pos hx),smul_eq_mul]

theorem Range.integral (h : r.Range a b) (f : Vec → ℝ) :
    (∫ x in r.strip a b, f x) = ∫ y in Icc a b, r.width y * f (r.map y) := by
  have hd : ∀ x ∈ middle a b, HasFDerivWithinAt r.map (fderiv ℝ r.map x) (middle a b) x :=
    fun x _ => (r.map_diff x).hasFDerivAt.hasFDerivWithinAt
  rw [setIntegral_congr_set (r.strip_eq a b),
    integral_image_eq_integral_abs_det_fderiv_smul volume (middle_measurable a b) hd h.injection,
    setIntegral_congr_fun (middle_measurable a b) (h.jacobian f),
    setIntegral_congr_set (middle_eq a b)]

theorem Range.integrable (h : r.Range a b) (f : Vec → ℝ) :
    IntegrableOn f (r.strip a b) volume ↔
      IntegrableOn (fun x => r.width x * f (r.map x)) (Icc a b) volume := by
  have hd : ∀ x ∈ middle a b, HasFDerivWithinAt r.map (fderiv ℝ r.map x) (middle a b) x :=
    fun x _ => (r.map_diff x).hasFDerivAt.hasFDerivWithinAt
  have he : IntegrableOn f (r.map '' middle a b) volume ↔
      IntegrableOn (fun x => r.width x * f (r.map x)) (middle a b) volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (middle_measurable a b) hd h.injection f).trans
      (integrableOn_congr_fun (h.jacobian f) (middle_measurable a b))
  unfold IntegrableOn
  rw [Measure.restrict_congr_set (r.strip_eq a b),Measure.restrict_congr_set (middle_eq a b)]
  exact he

end Vacuum.Geometry.Wedge
