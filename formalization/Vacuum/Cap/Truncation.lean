module

public import Vacuum.Cap.ScaleFaces
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Endpoint measure convergence for the scale faces and the
ordinary curvature integral. The limits use the same clock
and density as the physical oriented faces. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology

variable {P Q : Face} {n : ℕ} {ε a v : ℝ}

abbrev positive := Ioc 0 (1/5:ℝ)

def clip (a : ℝ) := if a ∈ positive then a else 1/5

theorem clip_in (a : ℝ) : clip a ∈ positive := by
  unfold clip
  split
  assumption
  constructor <;> norm_num

theorem approaching : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ positive :=
  Ioc_mem_nhdsGT (by norm_num)

theorem clip_eq (ha : a ∈ positive) : clip a = a := ite_eq_left ha

theorem clock_subset (ha : 0 ≤ a) : clockDomain a ⊆ clockDomain 0 := by
  rw [clock_domain,clock_domain]
  exact preimage_mono (prod_mono (Icc_subset_Icc ha le_rfl) Subset.rfl)

theorem clock_cover :
    AECover (volume.restrict (clockDomain 0)) (𝓝[>] (0:ℝ))
      (fun s => clockDomain (clip s)) := by
  refine ⟨?_,fun _ => measurableSet_Icc⟩
  filter_upwards [ae_restrict_mem (clock_compact 0).measurableSet,
    ae_restrict_of_ae (face_away 0)] with y hy hu
  rw [clock_domain,mem_preimage,split_clock] at hy
  have hp := lt_of_le_of_ne hy.1.1 hu.symm
  filter_upwards [approaching,Ioc_mem_nhdsGT hp] with s hs he
  rw [clip_eq hs,clock_domain,mem_preimage,split_clock]
  exact ⟨⟨he.2,hy.1.2⟩,hy.2⟩

theorem working_cover :
    AECover (volume.restrict working) (𝓝[>] (0:ℝ))
      (fun s => RatioBand.strip (clip s) (1/5)) := by
  refine ⟨?_,fun _ => (RatioBand.compact ..).measurableSet⟩
  filter_upwards [ae_restrict_mem working_measurable,
    ae_restrict_of_ae (Wedge.away 0 0)] with x hx hu
  obtain ⟨hv,hh,hz⟩ := RatioBand.strip_iff.mp hx
  have hp := lt_of_le_of_ne hh.1 (div_ne_zero hu (zero_lt_one.trans_le hv.1).ne').symm
  filter_upwards [approaching,Ioc_mem_nhdsGT hp] with s hs he
  rw [clip_eq hs]
  exact RatioBand.strip_iff.mpr ⟨hv,⟨he.2,hh.2⟩,hz⟩

theorem clock_integrable {f : FacePoint → ℝ} {H : ℝ}
    (hi : ∀ s ∈ positive, IntegrableOn f (clockDomain s))
    (hn : ∀ s ∈ positive, ∀ y ∈ clockDomain s, 0 ≤ f y)
    (hb : ∀ s ∈ positive, (∫ y in clockDomain s, f y) ≤ H) :
    IntegrableOn f (clockDomain 0) := by
  apply clock_cover.integrable_of_integral_bounded_of_nonneg_ae H
  · intro s
    rw [IntegrableOn,Measure.restrict_restrict_of_subset (clock_subset (clip_in s).1.le)]
    exact hi _ (clip_in s)
  · filter_upwards [clock_cover.ae_eventually_mem] with y hy
    obtain ⟨s,hs⟩ := hy.exists
    exact hn _ (clip_in s) y hs
  exact Eventually.of_forall (fun s => by
    rw [Measure.restrict_restrict_of_subset (clock_subset (clip_in s).1.le)]
    exact hb _ (clip_in s))

theorem clock_limit {f : FacePoint → ℝ} (hi : IntegrableOn f (clockDomain 0)) :
    Tendsto (fun s => ∫ y in clockDomain s, f y) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y in clockDomain 0, f y)) := by
  apply (clock_cover.integral_tendsto_of_countably_generated hi).congr'
  filter_upwards [approaching] with s hs
  rw [clip_eq hs,Measure.restrict_restrict_of_subset (clock_subset hs.1.le)]

theorem working_limit {f : Vec → ℝ} (hi : IntegrableOn f working) :
    Tendsto (fun s => boxIntegral s (1/5) f) (𝓝[>] (0:ℝ))
      (𝓝 (boxIntegral 0 (1/5) f)) := by
  apply (working_cover.integral_tendsto_of_countably_generated hi).congr'
  filter_upwards [approaching] with s hs
  rw [clip_eq hs,Measure.restrict_restrict_of_subset (working_subset hs.1.le le_rfl)]
  rfl

theorem Face.Positive.mass_finite (h : P.Positive n ε) (A : Multiplier) :
    IntegrableOn (P.weightedMass A) working := by
  have hm : AEStronglyMeasurable (P.weightedMass A) (volume.restrict working) := by
    apply working_cover.aestronglyMeasurable
    intro s
    rw [Measure.restrict_restrict_of_subset (working_subset (clip_in s).1.le le_rfl)]
    exact ((h.control (clip_in s).1 le_rfl).mass_cont A).aestronglyMeasurable
      (RatioBand.compact ..).measurableSet
  apply (h.whole.curvature.const_mul 2).mono' hm
  filter_upwards [ae_restrict_mem working_measurable,
    ae_restrict_of_ae (Wedge.away 0 0)] with x hx hu
  obtain ⟨hl,hr⟩ := A.range x (h.sample _ hx hu).region
  rw [Face.weightedMass,Real.norm_of_nonneg (mul_nonneg hl (P.curvature_nonneg x))]
  exact mul_le_mul_of_nonneg_right hr (P.curvature_nonneg x)

theorem pair_limit {f g : Vec → ℝ} (hf : IntegrableOn f working) (hg : IntegrableOn g working) :
    Tendsto (fun s => pairIntegral s (1/5) f g) (𝓝[>] (0:ℝ))
      (𝓝 (pairIntegral 0 (1/5) f g)) :=
  (working_limit hf).add (working_limit hg)

structure Slab (P Q : Face) (n : ℕ) (ε : ℝ) : Prop where
  north : P.Pair n ε
  south : Q.Pair n ε
  coherent : ∀ v ∈ rangeV, ∀ u ∈ Ioc 0 (v/5), P.coherent Q u v
  gauge : ∀ x ∈ window 0 (1/5), x 0 ≠ 0 →
    NormalizedAt P.M P.E x ∧ NormalizedAt Q.M Q.E x ∧
    NormalizedAt P.N P.F x ∧ NormalizedAt Q.N Q.F x

theorem Slab.physical (h : Slab P Q n ε) : Physical P Q n ε :=
  ⟨h.north.toPositive.whole,h.south.toPositive.whole,h.coherent⟩

theorem window_cut {x : Vec} (ha : a ∈ positive) (hx : x ∈ window a (1/5)) :
    x 1 ∈ rangeV ∧ x 0 ∈ Ioc 0 (x 1/5) := by
  obtain ⟨hv,hs,_⟩ := window_iff.mp hx
  have hp := zero_lt_one.trans_le hv.1
  have hu := (le_div_iff₀ hp).mp hs.1
  have hw := (div_le_iff₀ hp).mp hs.2
  exact ⟨hv,(mul_pos ha.1 hp).trans_le hu,by linarith only [hw]⟩

theorem window_of_gauge {M N : Lorentz} {E F : Tetrad} (ha : a ∈ positive)
    (h : ∀ v ∈ rangeV, ∀ u ∈ Ioc 0 (v/5), Atlas M N E F 0 u v)
    (g : ∀ x ∈ window a (1/5), NormalizedAt M E x ∧ NormalizedAt N F x) :
    Window 0 M N E F a (1/5) := by
  have hc (x : Vec) (hx : x ∈ window a (1/5)) :=
    h (x 1) (window_cut ha hx).1 (x 0) (window_cut ha hx).2
  have hm (x : Vec) (hx : x ∈ window a (1/5)) :
      Reserve M E 0 x ∧ Reserve N F 0 x := by
    have hl := (hc x hx).regular₁ (angles x)
    have hr := (hc x hx).regular₂ (angles x)
    rw [place_angles] at hl hr
    exact ⟨hl.weaken (by decide),hr.weaken (by decide)⟩
  have he := h 1 (by constructor <;> norm_num) (1/5) (by constructor <;> norm_num)
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,window_range ha.2,
    ⟨Wedge.ratio.strip_compact ..,fun x hx => (g x hx).1,
      fun x hx => (hm x hx).1.metric,fun x hx => (hm x hx).1.tetrad⟩,
    ⟨Wedge.ratio.strip_compact ..,fun x hx => (g x hx).2,
      fun x hx => (hm x hx).2.metric,fun x hx => (hm x hx).2.tetrad⟩,
    he.vacuum₁,he.vacuum₂,?_⟩
  intro x hx
  have ht := (hc x hx.1).transition (angles x) (collar_point hx.2)
  rwa [place_angles] at ht

theorem Slab.windows (h : Slab P Q n ε) (ha : a ∈ positive) : Windows P Q a (1/5) := by
  have g (x : Vec) (hx : x ∈ window a (1/5)) :=
    h.gauge x (window_mono ha.1.le le_rfl hx) (annular_of_window ha.1 hx).off
  exact ⟨ha.1,ha.2,window_of_gauge ha (fun v hv u hu => (h.coherent v hv u hu).1)
    (fun x hx => ⟨(g x hx).1,(g x hx).2.1⟩),
    window_of_gauge ha (fun v hv u hu => (h.coherent v hv u hu).2)
      (fun x hx => (g x hx).2.2)⟩

theorem Slab.time_integrable (h : Slab P Q n ε) (hv : v ∈ rangeV) (C : Cutoff) (A : Multiplier) :
    IntegrableOn (timeFlow P Q C A v) (clockDomain 0) := by
  obtain ⟨K,hk,hK⟩ := bounded_charts
  apply clock_integrable (H := 4*K*Face.priceCap ε*volume.real largeDisk)
  · exact fun s hs => (h.windows hs).flow_finite C A hv
  · exact fun s hs y hy => (h.windows hs).tilt_nonneg (clock_inside hv hy) C A
  · exact fun s hs => (h.windows hs).time_bound C A hv hk hK h.north h.south

theorem Slab.time_limit (h : Slab P Q n ε) (hv : v ∈ rangeV) (C : Cutoff) (A : Multiplier) :
    Tendsto (fun s => timeFlux P Q C A s v) (𝓝[>] (0:ℝ)) (𝓝 (timeFlux P Q C A 0 v)) :=
  clock_limit (h.time_integrable hv C A)

theorem Slab.time_finite (h : Slab P Q n ε) (hv : v ∈ rangeV) (C : Cutoff) (A : Multiplier)
    {K : ℝ} (hk : 1 ≤ K) (hK : chartBound K) :
    timeFlux P Q C A 0 v ∈ Icc 0 (4*K*Face.priceCap ε*volume.real largeDisk) := by
  constructor
  · apply ge_of_tendsto (h.time_limit hv C A)
    filter_upwards [approaching] with s hs
    apply setIntegral_nonneg measurableSet_Icc
    exact fun y hy => (h.windows hs).tilt_nonneg (clock_inside hv hy) C A
  apply le_of_tendsto (h.time_limit hv C A)
  exact approaching.mono fun s hs => (h.windows hs).time_bound C A hv hk hK h.north h.south

end Vacuum.Cap.Comparison
