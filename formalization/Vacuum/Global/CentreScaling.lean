module

public import Vacuum.Global.SpreadScale

/-!
# The centre as an anchor for a homothetic family (MS-R2)

A time-oriented isometry followed along a centre ray gives a scalar
differential inequality. Here the resulting pointwise bound is
identified with the normalized differential of the whole family,
and propagated to all of the given connected open region.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Ambient X I)

/-- Normalization on the shrinking ray and a fixed initial chart.
The derivative is required only at the anchor point. -/
structure CentreScaling (U : Set X) (H : ℝ → X → X) (o : X) (p : ℝ → X) : Prop where
  scales : A.Scaling A U H
  anchor : o ∈ U
  radial : ∃ (i : I) (r : R4) (ρ : ℝ), 0 < ρ ∧ o ∈ (A.base i).source ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), H t o = p t ∧ p t ∈ (A.base i).source ∧
      A.base i (p t) = t • r ∧ AxisAt (A.data i) r ρ t ∧
      fderiv ℝ (A.base i ∘ H t ∘ (A.base i).symm) (A.base i o) =
        t • ContinuousLinearMap.id ℝ R4

variable {A} {N : Ambient Y J} {U : Set X} {H : ℝ → X → X} {o x : X}
  {p : ℝ → X} {i : I} {j : J} {y : Y} {φ : OpenPartialHomeomorph X Y}

theorem ScaleAt.normalized {f : X → X} {t : ℝ} (h : A.ScaleAt A f t o)
    (hφ : A.IsometricImage N φ) (ht : 0 < t) (ho : o ∈ (A.base i).source)
    (hi : f o ∈ (A.base i).source) (hj : φ (f o) ∈ (N.base j).source)
    (hr : fderiv ℝ (A.base i ∘ f ∘ (A.base i).symm) (A.base i o) =
      t • ContinuousLinearMap.id ℝ R4) :
    scaledJet t (N.base j ∘ φ ∘ f ∘ (A.base i).symm) (A.base i o) =
      fderiv ℝ (A.chartEmbedding N φ i j) (A.base i (f o)) := by
  let Φ := A.chartEmbedding N φ i j
  let Ψ := A.base i ∘ f ∘ (A.base i).symm
  have he : Ψ (A.base i o) = A.base i (f o) := by
    simp only [Ψ,Function.comp_apply,(A.base i).left_inv ho]
  have h₁ : HasFDerivAt Φ (fderiv ℝ Φ (A.base i (f o))) (Ψ (A.base i o)) := by
    rw [he]
    exact (hφ.jets i j _ hi hj).deriv
  have h₂ := (h.jet i i ho hi).deriv
  rw [hr] at h₂
  have hEq : N.base j ∘ φ ∘ f ∘ (A.base i).symm =ᶠ[𝓝 (A.base i o)] Φ ∘ Ψ := by
    have hc : ContinuousAt (f ∘ (A.base i).symm) (A.base i o) :=
      (show ContinuousAt f ((A.base i).symm (A.base i o)) by
        rw [(A.base i).left_inv ho]; exact h.cont).comp
        ((A.base i).symm.continuousAt ((A.base i).map_source ho))
    have hs : (f ∘ (A.base i).symm) (A.base i o) ∈ (A.base i).source := by
      simpa only [Function.comp_apply,(A.base i).left_inv ho] using hi
    filter_upwards [hc.preimage_mem_nhds ((A.base i).open_source.mem_nhds hs)] with u hu
    change f ((A.base i).symm u) ∈ (A.base i).source at hu
    change N.base j (φ (f ((A.base i).symm u))) =
      N.base j (φ ((A.base i).symm (A.base i (f ((A.base i).symm u)))))
    rw [(A.base i).left_inv hu]
  rw [scaledJet,((h₁.comp _ h₂).congr_of_eventuallyEq hEq).fderiv]
  ext v : 1
  simp [Φ,smul_smul,ht.ne']

namespace CentreScaling
variable (C : A.CentreScaling U H o p) (E : A.IsometricImage N φ)
  (hlim : Tendsto (φ ∘ p) (𝓝[>] (0 : ℝ)) (𝓝 y))
include C E hlim

theorem small (hy : y ∈ (N.base j).source) :
    A.SmallAt (N.base j) (N.base j y) (fun t => φ ∘ H t) o := by
  obtain ⟨i,r,ρ,hρ,ho,haxis⟩ := C.radial
  let Φ := A.chartEmbedding N φ i j
  let F := fun t => φ ∘ H t
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (p t) ∈ (N.base j).source :=
    hlim.eventually ((N.base j).open_source.mem_nhds hy)
  have he : (fun t => Φ (t • r)) =ᶠ[𝓝[>] (0 : ℝ)] N.base j ∘ φ ∘ p := by
    filter_upwards [haxis] with t ht
    change N.base j (φ ((A.base i).symm (t • r))) = N.base j (φ (p t))
    rw [← ht.2.2.1,(A.base i).left_inv ht.2.1]
  have hlim' := ((N.base j).continuousAt hy).tendsto.comp hlim
  have hj : ∀ᶠ t in 𝓝[>] (0 : ℝ), AxisAt (A.data i) r ρ t ∧
      IsometryJet (A.data i) (N.data j) Φ (t • r) := by
    filter_upwards [haxis,hsrc] with t ht hs
    refine ⟨ht.2.2.2.1,?_⟩
    rw [← ht.2.2.1]
    exact E.jets i j _ ht.2.1 hs
  have hsmall := small_centre_derivative hρ hj
    (N.regular j _ ((N.base j).map_source hy)).toRegularAt (hlim'.congr' he.symm)
  have he' : (fun t => A.inCoords i F t (A.base i o)) =ᶠ[𝓝[>] (0 : ℝ)] φ ∘ p := by
    filter_upwards [haxis] with t ht
    simp only [inCoords,F,Function.comp_apply,(A.base i).left_inv ho,ht.1]
  refine ⟨i,ho,?_,((N.base j).continuousAt hy).tendsto.comp (hlim.congr' he'.symm),
    hsmall.of_bound (C := 1) ?_⟩
  · filter_upwards [he',hsrc] with t ht hs
    exact ht.symm ▸ hs
  filter_upwards [scale_pos,haxis,hsrc,C.scales.maps] with t ht hs hj hm
  obtain ⟨hp,hi,heq,-,hJ⟩ := hs
  rw [← hp] at hi heq hj
  have h' := (hm _ C.anchor).normalized E ht ho hi hj hJ
  rw [heq] at h'
  exact ⟨norm_nonneg _,(congrArg norm h').le.trans (by rw [one_mul])⟩

theorem propagate [T2Space Y] (hy : y ∈ (N.base j).source) (hx : x ∈ U) :
    A.SmallAt (N.base j) (N.base j y) (fun t => φ ∘ H t) x :=
  (C.scales.image E).spread C.anchor ((N.base j).map_source hy) (C.small E hlim hy) hx

end CentreScaling
end Vacuum.Global.Ambient
