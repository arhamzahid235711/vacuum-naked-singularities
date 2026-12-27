module

public import Vacuum.Global.FutureBranch

/-!
# Future timelike links from the local separation test

The signed energy remains negative along the chosen radial geodesic.
Its time orientation therefore cannot change. This gives an actual
witnessed causal link between the indicated events.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry Variation

variable {M : Lorentz} {σ K : Param → Vec} {T v : Vec → Vec} {q x : Vec}

theorem Variation.Fixed.timelike (h : Fixed M σ K v q x) (ho : Oriented M T)
    (hp : 0 < branch M T v x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    FutureTimelike (M.g (σ (t,x))) (T (σ (t,x))) (K (t,x)) := by
  have hv := branch_positive.mp hp
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      M.g (σ (s,x)) (K (s,x)) (K (s,x)) < 0 := by
    have he := h.constant hs
    simp only [speed,Lorentz.pair,separation,neg_neg] at he
    exact he.trans_lt hv.1
  refine ⟨hn t ht,?_⟩
  let b (s : ℝ) := M.g (σ (s,x)) (T (σ (s,x))) (K (s,x))
  have hb : ContinuousOn b (Icc 0 1) := by
    intro s hs
    have hh := h.along s hs
    have hz : ContinuousAt (fun u => σ (u,x)) s := (time_derivative hh.diff).continuousAt
    have hk : ContinuousAt (fun u => K (u,x)) s := (time_derivative hh.vel).continuousAt
    have hg := (M.g_diff hh.inside).continuousAt.comp (f := fun u => σ (u,x)) hz
    have ht := (ho.cont.continuousAt (M.isOpen.mem_nhds hh.inside)).comp (f := fun u => σ (u,x)) hz
    exact ((hg.clm_apply ht).clm_apply hk).continuousWithinAt
  have h₀ : b 0 < 0 := by simpa only [b,h.start,h.initial] using hv.2
  change b t < 0
  by_contra! hh
  have hs : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  obtain ⟨s,hst,he⟩ := intermediate_value_Icc ht.1 (hb.mono hs)
    (show (0:ℝ) ∈ Icc (b 0) (b t) from ⟨h₀.le,hh⟩)
  have hi := (h.along s (hs hst)).inside
  exact (lorentz_signature M hi).time_pair_ne (ho.time _ hi) (hn s (hs hst)) he

namespace Ambient
variable {X I : Type*} [TopologicalSpace X] {A : Ambient X I} {i : I}

theorem SymbolsC1.link (h : A.SymbolsC1)
    (hf : Fixed (h.chart i) σ K v q x)
    (hp : 0 < branch (h.chart i) (A.data i).T v x) :
    A.Link ((A.base i).symm x) ((A.base i).symm q) := by
  let e := A.base i
  let z := σ ∘ atPoint x
  let γ := e.symm ∘ z
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : A.CausalAt γ s := by
    have ha := hf.along s hs
    have hi : z s ∈ e.target := ha.inside
    have hz : ContDiffAt ℝ 1 z s :=
      (ha.smooth.of_le (by norm_num)).comp (f := atPoint x) s
        (contDiffAt_id.prodMk contDiffAt_const)
    have he : e ∘ γ =ᶠ[𝓝 s] z := by
      filter_upwards [hz.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hi)] with u hu
      exact e.right_inv hu
    have hdz : HasDerivAt z (K (s,x)) s := by
      have hh := time_derivative ha.diff
      rwa [ha.deriv.self_of_nhds] at hh
    refine ⟨(e.symm.continuousAt hi).comp hz.continuousAt,i,K (s,x),e.map_target hi,
      hz.congr_of_eventuallyEq he,hdz.congr_of_eventuallyEq he,Or.inr ?_⟩
    change (A.data i).timelike ((e ∘ γ) s) _
    rw [he.self_of_nhds]
    exact hf.timelike (h.oriented i) hp s hs
  have he := Link.segment zero_le_one hd
  have h₀ : γ 0 = e.symm x := congrArg e.symm hf.start
  have h₁ : γ 1 = e.symm q := congrArg e.symm hf.finish
  rwa [h₀,h₁] at he

end Ambient
end Vacuum.Global
