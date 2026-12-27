module

public import Vacuum.Repair.HadamardRow

/-!
# Exact smooth source factorization at the stationary state
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {f : X × State ι → ℝ} {z : X × State ι} {p : X} {t : ℝ}

lemma segment_deriv (z : X × State ι) (t : ℝ) :
    HasDerivAt (segment z) (0,z.2) t := by
  have hs := (hasDerivAt_id' t).smul_const z.2
  rw [one_smul] at hs
  exact (hasDerivAt_const t z.1).prodMk hs

lemma differentiate_segment (hf : ContDiffAt ℝ ∞ f (segment z t)) :
    HasDerivAt (f ∘ segment z) (∑ i, integrand f i z t * z.2 i) t := by
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (segment_deriv z t)
  rw [← vertical_sum z.2,map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  simpa only [integrand,mul_comm] using hh

theorem factor_integral (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (segment z t)) :
    (∑ i, row f i z * z.2 i) = f z - f (z.1,0) := by
  let F (i : ι) := fun t => integrand f i z t * z.2 i
  have hc (i) : ContinuousOn (F i) (Icc (0:ℝ) 1) :=
    (integrand_continuous i hf).mul continuousOn_const
  have hs : ContinuousOn (fun t => ∑ i, F i t) (Icc (0:ℝ) 1) :=
    continuousOn_finsetSum _ (fun i _ => hc i)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f ∘ segment z)
    (f':=fun t => ∑ i, F i t) (fun t ht =>
      differentiate_segment (hf t (by simpa using ht)))
    (hs.intervalIntegrable_of_Icc zero_le_one)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) (volume.restrict (Ioc 0 1)) :=
    (hc i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one,integral_finsetSum _ hi] at he
  simpa only [F,integral_mul_const,row,Function.comp_apply,segment,one_smul,
    zero_smul,Prod.mk.eta] using he

theorem factor_near (hf : ∀ᶠ w in 𝓝 (p,(0 : State ι)), ContDiffAt ℝ ∞ f w) :
    ∀ᶠ w in 𝓝 (p,(0 : State ι)),
      (∀ i, ContDiffAt ℝ ∞ (row f i) w) ∧ (∑ i, row f i w * w.2 i) = f w - f (w.1,0) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [ball_mem_nhds _ hr] with w hw
  exact ⟨fun i => row_smooth i (fun _ hz => hb hz) hw,
    factor_integral fun _ ht => hb (segment_in hw ht)⟩

theorem factor_zero (hf : ∀ᶠ w in 𝓝 (p,(0 : State ι)), ContDiffAt ℝ ∞ f w)
    (h₀ : ∀ᶠ y in 𝓝 p, f (y,0) = 0) :
    ∀ᶠ w in 𝓝 (p,(0 : State ι)),
      (∀ i, ContDiffAt ℝ ∞ (row f i) w) ∧ (∑ i, row f i w * w.2 i) = f w := by
  filter_upwards [factor_near hf,continuous_fst.continuousAt.eventually h₀] with w hw hz
  exact ⟨hw.1,by rw [hw.2,hz,sub_zero]⟩

end LocalWave
end Vacuum.Repair
