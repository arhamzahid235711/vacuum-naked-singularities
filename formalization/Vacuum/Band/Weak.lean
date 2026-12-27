module

public import Vacuum.Band.Strong

/-!
# The derivative as a distribution on a product chart

No cut is excised from the support of a test. The pointwise differential
is allowed to be undefined on the limiting graph, where the totalized
Fréchet differential is zero. The identity identifies its distribution
on the whole interior. It is tested against arbitrary directions and dual
vectors, so it applies to all components of tensor fields.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology MeasureTheory

namespace Vacuum.Band

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def WeakAt (ν : Measure X) (K : Set X) (F : ℝ × X → E) : Prop :=
  ∀ (a : ℝ × X) (e : E →L[ℝ] ℝ) (ψ : ℝ × X → ℝ),
    ContDiff ℝ 1 ψ → tsupport ψ ⊆ cylinder K →
    (∫ z, e (F z) * fderiv ℝ ψ z a ∂chart ν K) =
      -(∫ z, e (fderiv ℝ F z a) * ψ z ∂chart ν K)

variable [FiniteDimensional ℝ X] [BorelSpace X] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} [NeBot l]
  {K : Set X} {A L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {F : ℝ × X → E} {J : ι → ℝ × X → E}
  {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]

theorem GraphLimit.weak (h : GraphLimit l K A L σ d c J F) : WeakAt ν K F := by
  intro a e ψ hψ hs
  have hk : IsCompact (cylinder K) := isCompact_Icc.prod h.compact
  have hF : StrongL1 l (chart ν K) (fun i => e ∘ J i) (e ∘ F) :=
    StrongL1.from_uniform hk
      (h.app.mono fun _ hi => e.continuous.comp_continuousOn hi.cont)
      (e.continuous.comp_continuousOn h.ref.cont)
      (e.uniformContinuous.comp_tendstoUniformlyOn h.uniform)
  have hD : StrongL1 l (chart ν K) (fun i z => fderiv ℝ (e ∘ J i) z a)
      (fun z => e (fderiv ℝ F z a)) := by
    have hi := h.joint (ν := ν) (p := 1) le_rfl (by linarith [h.ref.pos])
    refine (hi.component (e.comp (ContinuousLinearMap.apply ℝ E a))).congr ?_
    filter_upwards [h.smooth] with i hi'
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    rw [(e.hasFDerivAt.comp z ((hi' z hz).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  exact StrongL1.weak_derivative a hk hF hD
    (h.smooth.mono fun i hi z hz =>
      e.differentiableAt.comp z ((hi z hz).differentiableAt (by simp))) hψ hs

end Vacuum.Band
