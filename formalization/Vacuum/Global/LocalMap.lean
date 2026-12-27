module

public import Vacuum.Global.JoinedUniversal
public import Vacuum.Global.CausalLink

/-!
# Time-oriented local isometries on one sheet

The unknown map need not be globally injective. The domain of the
comparison is an arbitrary open region of the competitor.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (M : Ambient X I) (N : Ambient Y J)

/-- A time-oriented local isometry near each point of a set. -/
def LocalMapOn (f : X → Y) (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ e : OpenPartialHomeomorph X Y,
    x ∈ e.source ∧ M.LocalImage N e ∧ f =ᶠ[𝓝 x] e

variable {M N} {f g : X → Y} {V W : Set X} {x : X} {e : OpenPartialHomeomorph X Y}

theorem LocalImage.causal (H : M.LocalImage N e) {γ : ℝ → X} {t : ℝ}
    (h : M.CausalAt γ t) (hs : γ t ∈ e.source) : N.CausalAt (e ∘ γ) t := by
  obtain ⟨hc,i,v,hi,hd,hv,hor⟩ := h
  obtain ⟨j,hj⟩ := N.cover (e (γ t))
  have hjt := H i j _ hs hi hj
  have he : N.base j ∘ e ∘ γ =ᶠ[𝓝 t] M.chartEmbedding N e i j ∘ (M.base i ∘ γ) := by
    filter_upwards [hc.preimage_mem_nhds ((M.base i).open_source.mem_nhds hi)] with s hs'
    exact (chartEmbedding_eval (M := M) (i := i) (N := N) (φ := e) (j := j)
      (x := γ s) hs').symm
  have hr : ContDiffAt ℝ 1 (M.chartEmbedding N e i j) ((M.base i ∘ γ) t) :=
    hjt.reg.of_le (by norm_num)
  refine ⟨(e.continuousAt hs).comp hc,j,_,hj,(hr.comp t hd).congr_of_eventuallyEq he,
    (hjt.deriv.comp_hasDerivAt t hv).congr_of_eventuallyEq he,?_⟩
  have hval : N.base j ((e ∘ γ) t) = M.chartEmbedding N e i j (M.base i (γ t)) :=
    he.self_of_nhds
  rw [hval]
  exact hor.imp hjt.null_push hjt.timelike_push

namespace LocalMapOn
variable (H : M.LocalMapOn N f V)
include H

theorem continuousAt (hx : x ∈ V) : ContinuousAt f x := by
  obtain ⟨e,he,_,h⟩ := H _ hx
  exact (e.continuousAt he).congr_of_eventuallyEq h

theorem inj_near (hx : x ∈ V) : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨e,he,_,h⟩ := H _ hx
  refine ⟨{y | f y = e y} ∩ e.source,inter_mem h (e.open_source.mem_nhds he),?_⟩
  intro p hp q hq heq
  exact e.injOn hp.2 hq.2 (hp.1.symm.trans (heq.trans hq.1))

theorem open_at (hx : x ∈ V) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e,he,_,h⟩ := H _ hx
  rw [map_congr h,h.self_of_nhds,e.map_nhds_eq he]

theorem congr (hv : IsOpen W) (hs : W ⊆ V) (h : EqOn f g W) : M.LocalMapOn N g W := by
  intro x hx
  obtain ⟨e,he,hm,heq⟩ := H x (hs hx)
  have ha : g =ᶠ[𝓝 x] f := (hv.eventually_mem hx).mono fun _ hy => (h hy).symm
  exact ⟨e,he,hm,ha.trans heq⟩

theorem jets (hx : x ∈ V) {i : I} {j : J} (hi : x ∈ (M.base i).source)
    (hj : f x ∈ (N.base j).source) :
    IsometryJet (M.data i) (N.data j) (N.base j ∘ f ∘ (M.base i).symm) (M.base i x) := by
  obtain ⟨e,he,hm,heq⟩ := H x hx
  rw [heq.self_of_nhds] at hj
  apply (hm i j x he hi hj).of_germ
  have ht : Tendsto (M.base i).symm (𝓝 (M.base i x)) (𝓝 x) := by
    simpa only [(M.base i).left_inv hi] using
      ((M.base i).symm.continuousAt ((M.base i).map_source hi)).tendsto
  exact (ht.eventually heq).mono fun _ h => congrArg (N.base j) h

theorem germ_closed [T2Space Y] (hD : N.SymbolsC1)
    (H' : M.LocalMapOn N g W) (hx : x ∈ V) (hx' : x ∈ W)
    (h : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g) : f =ᶠ[𝓝 x] g := by
  obtain ⟨e,he,hm,hf⟩ := H x hx
  obtain ⟨e',he',hm',hg⟩ := H' x hx'
  have hnear : ∃ᶠ y in 𝓝 x, e =ᶠ[𝓝 y] e' := by
    apply (h.and_eventually (hf.eventually_nhds.and hg.eventually_nhds)).mono
    rintro y ⟨h₀,h₁,h₂⟩
    change f =ᶠ[𝓝 y] e at h₁
    change g =ᶠ[𝓝 y] e' at h₂
    exact (h₁.symm.trans h₀).trans h₂
  exact (hf.trans (LocalImage.germ_closed hD hm hm' he he' hnear)).trans hg.symm

theorem germ_along [T2Space Y] (hD : N.SymbolsC1) (H' : M.LocalMapOn N g W)
    {S : Set X} (hS : IsPreconnected S) (hs : S ⊆ V ∩ W)
    {y : X} (hx : x ∈ S) (hy : y ∈ S) (h : f =ᶠ[𝓝 x] g) : f =ᶠ[𝓝 y] g := by
  let P (p : X) := f =ᶠ[𝓝 p] g
  have hloc (p : X) (hp : p ∈ S) : ∀ᶠ q in 𝓝[S] p, P p ↔ P q := by
    by_cases he : P p
    · exact (he.eventually_nhds.filter_mono nhdsWithin_le_nhds).mono
        (fun _ hq => iff_of_true he hq)
    have hnot : ¬ ∃ᶠ q in 𝓝 p, P q :=
      fun h' => he (H.germ_closed hD H' (hs hp).1 (hs hp).2 h')
    exact ((not_frequently.mp hnot).filter_mono nhdsWithin_le_nhds).mono
      (fun _ hq => iff_of_false he hq)
  exact (hS.induction₂ (fun x y => P x ↔ P y) hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp h

end LocalMapOn

theorem LocalMapOn.of_injective [Nonempty X] (H : M.LocalMapOn N f univ)
    (hi : Function.Injective f) :
    ∃ e : OpenPartialHomeomorph X Y, M.IsometricImage N e ∧ (e : X → Y) = f := by
  have he : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun _ => H.continuousAt (mem_univ _)) hi
    (IsOpenMap.of_nhds_le fun _ => (H.open_at (mem_univ _)).ge)
  exact ⟨IsOpenEmbedding.toOpenPartialHomeomorph f he,
    ⟨IsOpenEmbedding.toOpenPartialHomeomorph_source f he,fun _ _ x hi hj =>
      H.jets (mem_univ x) hi hj⟩,rfl⟩

end Vacuum.Global.Ambient
