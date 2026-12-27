module

public import Vacuum.Global.ScalePropagation
public import Vacuum.Global.CausalLink

/-!
# Families of local homotheties between Lorentzian atlases (MS-R2)

Shrinking a region in the source, then applying an isometric
embedding, gives this type of family. Smallness of the normalized
derivative at one point does not depend on the source chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global.Ambient

variable {X I Y J Z K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (A : Ambient X I) (N : Ambient Y J)

structure ScaleAt (F : X → Y) (t : ℝ) (x : X) : Prop where
  cont : ContinuousAt F x
  jet : ∀ i j, x ∈ (A.base i).source → F x ∈ (N.base j).source →
    IsometryJet ((A.data i).scaled t) (N.data j)
      (N.base j ∘ F ∘ (A.base i).symm) (A.base i x)

/-- An oriented homothety family eventually defined on one connected
open region. The representative outside that region is irrelevant. -/
structure Scaling (U : Set X) (F : ℝ → X → Y) : Prop where
  region : IsOpen U
  joined : IsPreconnected U
  maps : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ U, A.ScaleAt N (F t) t x

def inCoords (i : I) (F : ℝ → X → Y) : ℝ → R4 → Y :=
  fun t => F t ∘ (A.base i).symm

def SmallAt (e : OpenPartialHomeomorph Y R4) (q : R4) (F : ℝ → X → Y) (x : X) : Prop :=
  ∃ i, x ∈ (A.base i).source ∧ ScaleLimit e q (A.inCoords i F) (A.base i x)

variable {A N} {B : Ambient Z K} {U : Set X} {F : ℝ → X → Y}
  {x : X} {q : R4} {i k : I} {j : J} {φ : OpenPartialHomeomorph Y Z}

theorem ScaleAt.image {f : X → Y} {t : ℝ}
    (h : A.ScaleAt N f t x) (H : N.IsometricImage B φ) :
    A.ScaleAt B (φ ∘ f) t x := by
  refine ⟨H.continuous.continuousAt.comp h.cont,?_⟩
  intro i k hi hk
  obtain ⟨j,hj⟩ := N.cover (f x)
  have hjt := H.jets j k _ hj hk
  have hcurr := h.jet i j hi hj
  have he : (N.base j ∘ f ∘ (A.base i).symm) (A.base i x) = N.base j (f x) := by
    simp only [Function.comp_apply,(A.base i).left_inv hi]
  rw [← he] at hjt
  apply hcurr.comp_jet hjt
  have hc : ContinuousAt (f ∘ (A.base i).symm) (A.base i x) :=
    (show ContinuousAt f ((A.base i).symm (A.base i x)) by
      rw [(A.base i).left_inv hi]; exact h.cont).comp
      ((A.base i).symm.continuousAt ((A.base i).map_source hi))
  have h₀ : (f ∘ (A.base i).symm) (A.base i x) ∈ (N.base j).source := by
    simpa only [Function.comp_apply,(A.base i).left_inv hi] using hj
  filter_upwards [hc.preimage_mem_nhds ((N.base j).open_source.mem_nhds h₀)] with y hy
  change (f ((A.base i).symm y)) ∈ (N.base j).source at hy
  change B.base k (φ (f ((A.base i).symm y))) =
    B.base k (φ ((N.base j).symm (N.base j (f ((A.base i).symm y)))))
  rw [(N.base j).left_inv hy]

namespace Scaling
variable (h : A.Scaling N U F)
include h

theorem image (H : N.IsometricImage B φ) :
    A.Scaling B U (fun t => φ ∘ F t) := by
  refine ⟨h.region,h.joined,?_⟩
  filter_upwards [h.maps] with t ht
  exact fun x hx => (ht x hx).image H

theorem scaleMap {S : Set R4} (hi : S ⊆ (A.base i).target)
    (hu : MapsTo (A.base i).symm S U) (j : J) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ScaleMap (A.data i) (N.data j) (N.base j) S (A.inCoords i F t) t := by
  filter_upwards [h.maps] with t ht
  constructor
  · intro z hz
    exact (ht _ (hu hz)).cont.comp ((A.base i).symm.continuousAt (hi hz))
  intro z hz hj
  have he := (ht _ (hu hz)).jet i j ((A.base i).map_target (hi hz)) hj
  rw [(A.base i).right_inv (hi hz)] at he
  exact he

theorem change_chart (hx : x ∈ U) (hi : x ∈ (A.base i).source)
    (hk : x ∈ (A.base k).source)
    (hs : ScaleLimit (N.base j) q (A.inCoords i F) (A.base i x)) :
    ScaleLimit (N.base j) q (A.inCoords k F) (A.base k x) := by
  have eqi (t : ℝ) : A.inCoords i F t (A.base i x) = F t x := by
    simp only [inCoords,Function.comp_apply,(A.base i).left_inv hi]
  have eqk (t : ℝ) : A.inCoords k F t (A.base k x) = F t x := by
    simp only [inCoords,Function.comp_apply,(A.base k).left_inv hk]
  have def' : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t x ∈ (N.base j).source := by
    simpa only [eqi] using hs.defined
  refine ⟨by simpa only [eqk] using def',by simpa only [eqi,eqk] using hs.point,?_⟩
  let Ψ := A.base i ∘ (A.base k).symm
  have he : Ψ (A.base k x) = A.base i x := by simp only [Ψ,Function.comp_apply,(A.base k).left_inv hk]
  let J₀ := fderiv ℝ Ψ (A.base k x)
  refine hs.matrix.of_bound (C := ‖J₀‖) ?_
  filter_upwards [h.maps,def'] with t ht hsrc
  let Φ := N.base j ∘ A.inCoords i F t
  have hder : HasFDerivAt Φ (fderiv ℝ Φ (A.base i x)) (A.base i x) :=
    ((ht x hx).jet i j hi hsrc).deriv
  have hd' : HasFDerivAt Φ (fderiv ℝ Φ (A.base i x)) (Ψ (A.base k x)) := he.symm ▸ hder
  have hEq : N.base j ∘ A.inCoords k F t =ᶠ[𝓝 (A.base k x)] Φ ∘ Ψ := by
    have hc := (A.base k).symm.continuousAt ((A.base k).map_source hk)
    filter_upwards [hc.preimage_mem_nhds ((A.base i).open_source.mem_nhds
      (show (A.base k).symm (A.base k x) ∈ (A.base i).source by
        rwa [(A.base k).left_inv hk]))] with y hy
    change (A.base k).symm y ∈ (A.base i).source at hy
    simp only [Φ,Ψ,inCoords,Function.comp_apply,(A.base i).left_inv hy]
  have heq : scaledJet t (N.base j ∘ A.inCoords k F t) (A.base k x) =
      (scaledJet t Φ (A.base i x)).comp J₀ := by
    unfold scaledJet
    rw [((hd'.comp _ (A.change k i x hk hi).deriv).congr_of_eventuallyEq hEq).fderiv]
    rfl
  rw [heq]
  exact ⟨norm_nonneg _,(ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_comm _ _).le⟩

theorem smallAt_iff (hx : x ∈ U) (hi : x ∈ (A.base i).source) :
    A.SmallAt (N.base j) q F x ↔ ScaleLimit (N.base j) q (A.inCoords i F) (A.base i x) := by
  constructor
  · rintro ⟨k,hk,hs⟩
    exact h.change_chart hx hk hi hs
  exact fun hs => ⟨i,hi,hs⟩

end Scaling
end Vacuum.Global.Ambient
