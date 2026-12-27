module

public import Vacuum.Global.RegularComparison

/-!
# Local spacelike levels decrease on causal links

The strict differential inequality is needed only where the level
function is positive. The chart used to witness causality can differ
from the one used to give the supporting gradient.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I}
  {γ : ℝ → X} {L : X → ℝ} {x y : X} {W : Set X} {t s : ℝ} {i : I}

theorem CausalAt.chart (h : M.CausalAt γ t) (hi : γ t ∈ (M.base i).source) :
    ∃ v, HasDerivAt (M.base i ∘ γ) v t ∧
      ((M.data i).null (M.base i (γ t)) v ∨ (M.data i).timelike (M.base i (γ t)) v) := by
  obtain ⟨hc,j,u,hj,_,hd,hu⟩ := h
  have he := M.change j i (γ t) hj hi
  let Ψ := M.base i ∘ (M.base j).symm
  have hg : M.base i ∘ γ =ᶠ[𝓝 t] Ψ ∘ (M.base j ∘ γ) := by
    filter_upwards [hc.eventually ((M.base j).open_source.eventually_mem hj)] with s hs
    exact (congrArg (M.base i) ((M.base j).left_inv hs)).symm
  refine ⟨_,(he.deriv.comp_hasDerivAt t hd).congr_of_eventuallyEq hg,?_⟩
  change (M.data i).null ((M.base i ∘ γ) t) _ ∨ (M.data i).timelike ((M.base i ∘ γ) t) _
  rw [hg.self_of_nhds]
  exact hu.imp he.null_push he.timelike_push

theorem Decreasing.derivative (h : M.Decreasing L (γ t)) (hc : M.CausalAt γ t) :
    ∃ d < (0:ℝ), HasDerivAt (L ∘ γ) d t := by
  obtain ⟨i,hi,hr,w,hw,he⟩ := h
  obtain ⟨v,hv,hq⟩ := hc.chart hi
  have hd := (hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hv
  have hg := (M.regular i _ ((M.base i).map_source hi)).toRegularAt
  refine ⟨_,?_,hd.congr_of_eventuallyEq ?_⟩
  · rw [he]
    exact hq.elim (hg.signature.future_pair hg.orient hw)
      (hg.signature.timelike_pair hg.orient hw)
  filter_upwards [hc.1.eventually ((M.base i).open_source.eventually_mem hi)] with u hu
  exact (congrArg L ((M.base i).left_inv hu)).symm

theorem monotone_positive {f : ℝ → ℝ} (hst : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Icc s t, 0 < f u → ∃ d < (0:ℝ), HasDerivAt f d u)
    (hp : 0 < f t) : f t ≤ f s := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hc
  have hm : f t ≤ f u := hmax (right_mem_Icc.mpr hst)
  rcases hu.1.eq_or_lt with he|hlt
  · rwa [he]
  obtain ⟨d,hneg,hder⟩ := hd _ hu (hp.trans_le hm)
  have hh := hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE u)
  obtain ⟨v,hs,hv,hd'⟩ := (((eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin.and (hh.eventually (eventually_lt_nhds hneg)))).exists
  change v < u at hv
  rw [slope_def_field] at hd'
  have hle : f v ≤ f u := hmax (show v ∈ Icc s t from ⟨hs.le,hv.le.trans hu.2⟩)
  exact (hd'.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hv.le))).elim

def LocalLevel (M : Ambient X I) (W : Set X) (L : X → ℝ) : Prop :=
  IsOpen W ∧ ContinuousOn L W ∧ ∀ x ∈ W, 0 < L x → M.Decreasing L x

theorem LocalLevel.arc (h : M.LocalLevel W L) (hst : s ≤ t)
    (hc : ∀ u ∈ Icc s t, M.CausalAt γ u) (hw : ∀ u ∈ Icc s t, γ u ∈ W)
    (hp : 0 < L (γ t)) : L (γ t) ≤ L (γ s) := by
  have hh : ContinuousOn γ (Icc s t) := fun u hu => (hc u hu).1.continuousWithinAt
  exact monotone_positive hst (h.2.1.comp hh hw)
    (fun u hu hpos => (h.2.2 _ (hw u hu) hpos).derivative (hc u hu)) hp

end Vacuum.Global.Ambient
