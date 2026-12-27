module

public import Vacuum.Global.OverlapExit
public import Vacuum.Global.AmbientImage
public import Vacuum.Global.PastEndpoint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The embedding from the competitor into the null complete spacetime

Use the inverse function theorem on overlap charts. The derivative
calculation holds in a whole neighborhood and the inverse preserves
the time orientation. The final conclusion has the embedding's
source on the competitor, as required for maximal comparison.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem IsometryJet.inverse {D E : CoordinateData} {f : OpenPartialHomeomorph R4 R4}
    {x : R4} (h : IsometryJet D E f x) (hx : x ∈ f.source) :
    IsometryJet E D f.symm (f x) := by
  obtain ⟨J,hJ⟩ := h.invertible
  have hy := f.map_source hx
  have hr : ContDiffAt ℝ 2 f.symm (f x) :=
    f.contDiffAt_symm (f₀' := J) hy (by rw [f.left_inv hx,hJ]; exact h.deriv)
      (by rw [f.left_inv hx]; exact h.reg)
  have ht : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    simpa only [f.left_inv hx] using hr.continuousAt.tendsto
  have he : f ∘ f.symm =ᶠ[𝓝 (f x)] id :=
    (eventually_mem_set.mpr (f.open_target.mem_nhds hy)).mono fun _ hz => f.right_inv hz
  have hc : ∀ᶠ z in 𝓝 (f x), ∀ v, fderiv ℝ f (f.symm z) (fderiv ℝ f.symm z v) = v := by
    filter_upwards [he.eventually_nhds,hr.eventually (by norm_num),
      ht.eventually (h.reg.eventually (by norm_num))] with z he' hr' hf v
    change f ∘ f.symm =ᶠ[𝓝 z] id at he'
    have e := he'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hf.differentiableAt (by norm_num))
      (hr'.differentiableAt (by norm_num)),fderiv_id] at e
    exact DFunLike.congr_fun e v
  refine ⟨h.tgt,by rw [f.left_inv hx]; exact h.src,hr,?_,?_⟩
  · filter_upwards [he,hc,ht.eventually h.metric] with z he' hc' hm u v
    have e := hm (fderiv ℝ f.symm z u) (fderiv ℝ f.symm z v)
    change f (f.symm z) = z at he'
    rw [he',hc',hc'] at e
    exact e.symm
  have hj := hc.self_of_nhds (E.T (f x))
  rw [f.left_inv hx] at hj
  rw [f.left_inv hx,h.metric_at,hj,h.tgt.signature.symm]
  exact h.future

namespace PhysicalAtlas
variable {X P I Y J B : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace Y] [TopologicalSpace B]
    {A : PhysicalAtlas X P I} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}

theorem Overlap.reverse (h : A.Overlap N φ) (he : φ.target = univ) :
    N.IsometricImage A.ambient φ.symm := by
  refine ⟨he,?_⟩
  intro j i y hj hi
  have hy : y ∈ φ.target := by rw [he]; exact mem_univ _
  have hj' : φ (φ.symm y) ∈ (N.base j).source := by rwa [φ.right_inv hy]
  let f := A.ambient.chartEmbedding N φ i j
  have hx : A.base i (φ.symm y) ∈ f.source := by
    refine ⟨(A.base i).map_source hi,?_⟩
    change (A.base i).symm (A.base i (φ.symm y)) ∈ (φ.trans (N.base j)).source
    rw [(A.base i).left_inv hi]
    exact ⟨φ.map_target hy,hj'⟩
  have hjet : IsometryJet (A.data i) (N.data j) f (A.base i (φ.symm y)) :=
    h i j _ (φ.map_target hy) hi hj'
  have hval : f (A.base i (φ.symm y)) = N.base j y := by
    change A.chartMap φ (N.base j) i _ = _
    rw [chartMap_eval φ _ hi,φ.right_inv hy]
  have hrev := hjet.inverse hx
  rw [hval] at hrev
  exact hrev

/-- Universal comparison under the open overlap and no-pair inputs.
The interior embedding is precisely the inverse of the given overlap. -/
theorem Joined.embedding [T2Space P] [T2Space X] [T2Space Y]
    [SecondCountableTopology Y] [FirstCountableTopology X]
    {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace W]
    [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (D : A.Joined Y₁ Y₂ W) (h : A.Overlap N φ) (hn : NoBoundaryPair φ)
    {attach : Y → B} {mark : Set B} (hp : N.PastEndpoints attach mark)
    (hv : Ambient.Collared attach mark φ.target) :
    N.IsometricImage A.ambient φ.symm :=
  h.reverse (D.covers h hn hp hv)

end PhysicalAtlas
end Vacuum.Global
