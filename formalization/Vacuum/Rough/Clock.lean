module

public import Vacuum.Optical.Parameter
public import Vacuum.Analysis.LocalIntegral

/-!
# A direction-dependent outgoing clock

A one-sided collar of a moving cut is parametrized by the exterior
ratio z. Pointwise differentiation in z alone suffices for the
fiberwise pullback. In particular angular slopes of the cut are not
discarded from a putative isotropic Jacobian bound.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough

variable {D E : Type*} {b κ c : ℝ} {K : Set (ℝ × D)} {S : Set D}
  {Λ : D → ℝ → ℝ}

structure Clock (S : Set D) (K : Set (ℝ × D)) (Λ : D → ℝ → ℝ) (b κ c : ℝ) : Prop where
  rate : 0 < c
  time : ∀ y ∈ S, ∀ z, z ∈ Ioo 0 b → (Λ y z,y) ∈ K
  regular : ∀ y ∈ S, ∀ z, z ∈ Ioo 0 b → DifferentiableAt ℝ (Λ y) z
  speed : ∀ y ∈ S, ∀ z, z ∈ Ioo 0 b → c*z^(-2*κ) ≤ deriv (Λ y) z

namespace Clock
variable (h : Clock S K Λ b κ c)
include h

theorem increasing (y : D) (hy₀ : y ∈ S) : StrictMonoOn (Λ y) (Ioo 0 b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun z hz => (h.regular y hy₀ z hz).continuousAt.continuousWithinAt)
  intro z hz
  have hz' := interior_subset hz
  exact lt_of_lt_of_le (mul_pos h.rate (Real.rpow_pos_of_pos hz'.1 _)) (h.speed y hy₀ z hz')

theorem change [NormedAddCommGroup E] (R : ℝ × D → E) (y : D) (hy₀ : y ∈ S)
    (hi : Integrable (fun s => K.indicator (fun p => ‖R p‖^2) (s,y))) :
    IntegrableOn (fun z => |deriv (Λ y) z| * ‖R (Λ y z,y)‖^2) (Ioo 0 b) ∧
    (∫ z in Ioo 0 b, |deriv (Λ y) z| * ‖R (Λ y z,y)‖^2) ≤
      ∫ s, K.indicator (fun p => ‖R p‖^2) (s,y) := by
  let f (s : ℝ) := K.indicator (fun p => ‖R p‖^2) (s,y)
  have hh : ∀ z ∈ Ioo 0 b, HasDerivWithinAt (Λ y) (deriv (Λ y) z) (Ioo 0 b) z :=
    fun z hz => (h.regular y hy₀ z hz).hasDerivAt.hasDerivWithinAt
  have hinj := (h.increasing y hy₀).injOn
  have eq : (fun z => |deriv (Λ y) z| * ‖R (Λ y z,y)‖^2)
      =ᵐ[volume.restrict (Ioo (0:ℝ) b)] fun z => |deriv (Λ y) z| • f (Λ y z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    simp [f,indicator_of_mem (h.time y hy₀ z hz)]
  have hn : 0 ≤ᵐ[volume] f := .of_forall fun s =>
    indicator_nonneg (fun p _ => sq_nonneg ‖R p‖) _
  constructor
  · exact ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hh hinj f).mp hi.integrableOn).congr eq.symm
  rw [integral_congr_ae eq,← integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hh hinj f]
  exact setIntegral_le_integral hi hn

variable [NormedAddCommGroup E] [MeasurableSpace D] {ν : Measure D}
    [IsFiniteMeasure ν]

/-- A measurable nonnegative density bounded by a multiple of the pulled
back actual square plus an integrable radial error is integrable. No
joint measurability of the derivative of the inverse clock is needed. -/
theorem dominated {R : ℝ × D → E} (hs : ∀ᵐ y ∂ν, y ∈ S) (hk : MeasurableSet K)
    (hi : IntegrableOn (fun p => ‖R p‖^2) K (volume.prod ν))
    {g : ℝ × D → ℝ} (hg : AEStronglyMeasurable g ((volume.restrict (Ioo 0 b)).prod ν))
    {e : ℝ → ℝ} (he : IntegrableOn e (Ioo 0 b))
    {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ y ∈ S, ∀ z, z ∈ Ioo 0 b →
      ‖g (z,y)‖ ≤ A*(|deriv (Λ y) z| * ‖R (Λ y z,y)‖^2) + e z) :
    Integrable g ((volume.restrict (Ioo 0 b)).prod ν) := by
  let f := K.indicator (fun p => ‖R p‖ ^ 2)
  have hf : Integrable f (volume.prod ν) := hi.integrable_indicator hk
  have hu := (integrable_prod_iff' hf.aestronglyMeasurable).mp hf
  have hd : ∀ᵐ y ∂ν, IntegrableOn (fun z => g (z,y)) (Ioo 0 b) ∧
      (∫ z in Ioo 0 b, ‖g (z,y)‖) ≤ A*(∫ s, f (s,y)) + ∫ z in Ioo 0 b, e z := by
    filter_upwards [hu.1,hg.prod_swap.prodMk_left,hs] with y hy hm hy₀
    obtain ⟨hd,hle⟩ := h.change R y hy₀ hy
    have maj : ∀ᵐ z ∂volume.restrict (Ioo (0:ℝ) b),
        ‖g (z,y)‖ ≤ A*(|deriv (Λ y) z| * ‖R (Λ y z,y)‖^2) + e z :=
      (ae_restrict_mem measurableSet_Ioo).mono fun z hz => hb y hy₀ z hz
    have hb' := (hd.const_mul A).add he
    have hgi : IntegrableOn (fun z => g (z,y)) (Ioo 0 b) := hb'.mono' hm maj
    refine ⟨hgi,(integral_mono_ae hgi.norm hb' maj).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (hd.const_mul A) he,integral_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hle ha) _
  refine (integrable_prod_iff' hg).mpr ⟨hd.mono fun _ hy => hy.1,?_⟩
  refine ((hf.integral_prod_right.const_mul A).add (integrable_const
    (∫ z in Ioo 0 b, e z))).mono' hg.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [hd] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hy.2

end Clock
end Vacuum.Rough
