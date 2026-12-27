module

public import Vacuum.Geometry.RoundError
public import Vacuum.Geometry.FrameDivergence

/-!
The physical measure times the angular partition. The derivative
error is integrated against the original physical volume. Both
integrability statements are proved on the closed signed wedge.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set Filter MeasureTheory

def portion (μ : Measure Vec) : Measure Vec :=
  μ.withDensity fun x => ENNReal.ofReal (partition x)

def localize (X : Vec → Vec) (x : Vec) : Vec := partition x • X x

variable {M : Lorentz} {X : Vec → Vec} {a b : Vec} {r : Wedge}
  {μ : Measure Vec} {f : Vec → ℝ}

theorem portion_le (μ : Measure Vec) : portion μ ≤ μ := by
  refine le_trans (withDensity_mono (g:=1) (Eventually.of_forall fun x => ?_))
    withDensity_one.le
  exact ENNReal.ofReal_le_one.mpr (partition_range x).2

theorem portion_integral (μ : Measure Vec) (f : Vec → ℝ) :
    (∫ x, f x ∂portion μ) = ∫ x, partition x * f x ∂μ := by
  rw [portion,integral_withDensity_eq_integral_toReal_smul₀
    partition_continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (partition_range _).1,smul_eq_mul]

theorem portion_integrable (hi : Integrable f μ) :
    Integrable (fun x => partition x * f x) μ := by
  have hh := hi.mono_measure (portion_le μ)
  rw [portion,integrable_withDensity_iff_integrable_smul₀'
    partition_continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
  simpa only [ENNReal.toReal_ofReal (partition_range _).1,smul_eq_mul] using hh

theorem leakage_continuous {S : Set Vec} (hc : ContinuousOn X S) :
    ContinuousOn (leakage X) S := by
  have hd : ContinuousOn (fderiv ℝ partition) S :=
    fun _ _ => ((partition_reg _).continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact hd.clm_apply hc

variable (h : r.Regular M X a b)
include h

theorem leakage_integrable : Integrable (leakage X) (M.volumeOn (r.strip a b)) := by
  have hs := r.strip_compact a b
  rw [M.physical_integrable hs.measurableSet h.domain]
  exact ((M.volumeContinuous h.domain).mul (leakage_continuous h.cont)).integrableOn_compact hs

theorem local_div :
    M.divergence (localize X) =ᵐ[M.volumeOn (r.strip a b)]
      fun x => partition x * M.divergence X x + leakage X x := by
  have he : ∀ᵐ x ∂M.volumeOn (r.strip a b), x 0 ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (Wedge.away 0 0))
  filter_upwards [M.volume_mem (r.strip_compact a b).measurableSet,he] with x hx hn
  exact M.div_weight (partition_diff _) (h.diff _ hx hn)

theorem local_regular : r.Regular M (localize X) a b :=
  ⟨h.range,h.side,h.domain,partition_continuous.continuousOn.smul h.cont,
    fun x hx hn => (partition_diff x).smul (h.diff x hx hn),
    ((portion_integrable h.integrable).add (leakage_integrable h)).congr (local_div h).symm⟩

theorem partition_gauss :
    (∫ x, M.divergence X x ∂portion (M.volumeOn (r.strip a b))) +
      (∫ x, leakage X x ∂M.volumeOn (r.strip a b)) = r.net M (localize X) a b := by
  rw [← (local_regular h).gauss,integral_congr_ae (local_div h),portion_integral,
    integral_add (portion_integrable h.integrable) (leakage_integrable h)]

end Vacuum.Geometry.Spin.Spherical.Round
