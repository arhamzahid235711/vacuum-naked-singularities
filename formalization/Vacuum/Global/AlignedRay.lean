module

public import Vacuum.Global.FanBridge

/-!
# Late anchors on a continued null image

The lifted image equality is proved only at strictly earlier times.
The level differential and the geodesic crossing derivative coincide
at the source endpoint, before any map is defined there.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open CoordinateData

variable {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {M : Ambient X I} {A : PhysicalAtlas Y P J} {i : I} {j : J}
  {γ : ℝ → X} {ψ : ℝ → Y} {S : Set ℝ} {a b c : ℝ}
  {L : X → ℝ} {V : Set X} {f : X → Y} {r : X}

def SymbolsC3 (M : Ambient X I) : Prop :=
  ∀ i z, z ∈ (M.base i).target → ContDiffAt ℝ 3 (M.data i).Γ z

theorem SymbolsC3.one (h : M.SymbolsC3) : M.SymbolsC1 :=
  fun i x hx => (h i x hx).of_le (by norm_num)

theorem OpenGeodesic.phase_near (h : M.OpenGeodesic S γ) (hs : S ∈ 𝓝 0)
    (hi : γ 0 ∈ (M.base i).source) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (M.phase i γ)
      ((M.data i).spray (M.phase i γ t)) t := by
  have hc := h.cont _ (mem_of_mem_nhds hs)
  filter_upwards [hs,hc.preimage_mem_nhds ((M.base i).open_source.mem_nhds hi)] with t ht hu
  exact h.phase_deriv ht hu

theorem Crossing.negative (h : M.Crossing r L γ a b)
    (hi : γ 0 ∈ (M.base i).source)
    (hL : ContDiffAt ℝ 3 (L ∘ (M.base i).symm) (M.phase i γ 0).1) :
    fderiv ℝ (L ∘ (M.base i).symm) (M.phase i γ 0).1 (M.phase i γ 0).2 < 0 := by
  obtain ⟨d,hd,he⟩ := h.transverse
  have ht : (0:ℝ) ∈ Ioo a b := ⟨h.left,h.right⟩
  have h₀ := h.geodesic.diff _ _ ht hi
  have hg : HasDerivAt (L ∘ γ)
      (fderiv ℝ (L ∘ (M.base i).symm) (M.phase i γ 0).1 (M.phase i γ 0).2) 0 := by
    apply ((hL.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := M.base i ∘ γ) 0 h₀.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [(h.geodesic.cont _ ht).preimage_mem_nhds
      ((M.base i).open_source.mem_nhds hi)] with t ht'
    exact congrArg L ((M.base i).left_inv ht').symm
  exact (hg.unique he).trans_lt hd

theorem LocalMapOn.aligned (h : M.LocalMapOn A.ambient f V)
    (hγ : M.Crossing r L γ a b) (hv : MapsTo γ (Ioo a 0) V)
    (hc : c ∈ Ioo a (0:ℝ)) (hψ : A.ambient.OpenGeodesic (Ioi c) ψ)
    (he : EqOn ψ (f ∘ γ) (Ioo c 0))
    (hi : γ 0 ∈ (M.base i).source) (hj : ψ 0 ∈ (A.base j).source) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), MatchedAnchor M i A j f (M.phase i γ) (A.ambient.phase j ψ) s := by
  have ht : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using continuous_neg.tendsto (0:ℝ) : Tendsto Neg.neg (𝓝 0) (𝓝 (0:ℝ))).mono_left
      nhdsWithin_le_nhds
  have ha := (hγ.geodesic.cont 0 ⟨hγ.left,hγ.right⟩).preimage_mem_nhds
    ((M.base i).open_source.mem_nhds hi)
  have hb := (hψ.cont 0 hc.2).preimage_mem_nhds ((A.base j).open_source.mem_nhds hj)
  filter_upwards [ht.eventually (eventually_gt_nhds hc.2),ht.eventually ha,ht.eventually hb,
    eventually_mem_nhdsWithin] with s hs h₁ h₂ hs'
  have h₃ : -s ∈ Ioo c 0 := ⟨hs,neg_lt_zero.mpr hs'⟩
  have h₄ : -s ∈ Ioo a 0 := ⟨hc.1.trans hs,h₃.2⟩
  have heq : ψ =ᶠ[𝓝 (-s)] f ∘ γ := he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h₃)
  have hpos : ψ (-s) = f (γ (-s)) := heq.self_of_nhds
  have h₅ : f (γ (-s)) ∈ (A.base j).source := hpos ▸ h₂
  have hder := h.velocity hγ.geodesic (show -s ∈ Ioo a b from
    ⟨h₄.1,h₄.2.trans hγ.right⟩) (hv h₄) h₁ h₅
  have hvel := hder.congr_of_eventuallyEq (heq.fun_comp (A.base j))
  have hcoord : (M.base i).symm (approach (M.phase i γ) s).1 = γ (-s) :=
    (M.base i).left_inv h₁
  constructor
  · rw [hcoord]; exact h₅
  rw [hcoord]
  refine Prod.ext (congrArg (A.base j) hpos) ?_
  change s • deriv (A.base j ∘ ψ) (-s) =
    fderiv ℝ (A.base j ∘ f ∘ (M.base i).symm) (M.base i (γ (-s)))
      (s • deriv (M.base i ∘ γ) (-s))
  rw [hvel.deriv,map_smul]
  rfl

end Vacuum.Global.Ambient
