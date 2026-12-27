module

public import Vacuum.Exterior.IncomingSection

/-!
First angular jets in the limiting expansion calculation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} {l : Filter ι}
  {a : ι → Label} {y : Label} {f : ι → Label → E} {g : Label → E}

/-- The derivative is the ambient angular derivative, including when the
observations lie on the boundary of a measuring square. -/
structure First (l : Filter ι) (a : ι → Label) (y : Label) (f : ι → Label → E)
    (g : Label → E) : Prop where
  here : DifferentiableAt ℝ g y
  there : ∀ᶠ i in l, DifferentiableAt ℝ (f i) (a i)
  val : Tendsto (fun i => f i (a i)) l (𝓝 (g y))
  der : Tendsto (fun i => fderiv ℝ (f i) (a i)) l (𝓝 (fderiv ℝ g y))

namespace First
variable (h : First l a y f g)
include h

theorem comp {H : E → F} (hH : ContDiffAt ℝ 1 H (g y)) :
    First l a y (fun i => H ∘ f i) (H ∘ g) := by
  have ht := h.val.eventually (hH.eventually (by simp))
  have hd := hH.differentiableAt one_ne_zero
  refine ⟨hd.comp y h.here,?_,hH.continuousAt.tendsto.comp h.val,?_⟩
  · filter_upwards [ht,h.there] with i hi hf
    exact (hi.differentiableAt one_ne_zero).comp _ hf
  have hh := ((hH.continuousAt_fderiv one_ne_zero).tendsto.comp h.val).prodMk_nhds h.der
  have hc : Continuous (fun p : (E →L[ℝ] F) × (Label →L[ℝ] E) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  rw [fderiv_comp y hd h.here]
  refine (hc.continuousAt.tendsto.comp hh).congr' ?_
  filter_upwards [ht,h.there] with i hi hf
  exact (fderiv_comp _ (hi.differentiableAt one_ne_zero) hf).symm

theorem prod {p : ι → Label → F} {q : Label → F} (hp : First l a y p q) :
    First l a y (fun i z => (f i z,p i z)) (fun z => (g z,q z)) := by
  refine ⟨h.here.prodMk hp.here,?_,h.val.prodMk_nhds hp.val,?_⟩
  · exact (h.there.and hp.there).mono fun _ hh => hh.1.prodMk hh.2
  rw [(h.here.hasFDerivAt.prodMk hp.here.hasFDerivAt).fderiv]
  let L : ((Label →L[ℝ] E) × (Label →L[ℝ] F)) ≃L[ℝ] (Label →L[ℝ] E × F) :=
    ContinuousLinearMap.prodL ℝ
  refine (L.continuous.continuousAt.tendsto.comp (h.der.prodMk_nhds hp.der)).congr' ?_
  filter_upwards [h.there,hp.there] with i hf hi
  exact (hf.hasFDerivAt.prodMk hi.hasFDerivAt).fderiv.symm

theorem congr {p : ι → Label → E} {q : Label → E}
    (hp : ∀ᶠ i in l, p i =ᶠ[𝓝 (a i)] f i) (hq : q =ᶠ[𝓝 y] g) : First l a y p q := by
  refine ⟨h.here.congr_of_eventuallyEq hq,?_,?_,?_⟩
  · exact (h.there.and hp).mono fun _ he => he.1.congr_of_eventuallyEq he.2
  · rw [hq.self_of_nhds]
    exact h.val.congr' (hp.mono fun _ he => he.self_of_nhds.symm)
  rw [hq.fderiv_eq]
  exact h.der.congr' (hp.mono fun _ he => he.symm.fderiv_eq)

theorem apply {u : ι → Label} {v : Label} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => D (u i) (f i) (a i)) l (𝓝 (D v g y)) := by
  have hc : Continuous (fun p : (Label →L[ℝ] E) × Label => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (h.der.prodMk_nhds hu)


theorem add {p : ι → Label → E} {q : Label → E} (hp : First l a y p q) :
    First l a y (fun i z => f i z + p i z) (fun z => g z + q z) :=
  (h.prod hp).comp (H := fun u => u.1 + u.2) (by fun_prop)

theorem smul {p : ι → Label → ℝ} {q : Label → ℝ} (hp : First l a y p q) :
    First l a y (fun i z => p i z • f i z) (fun z => q z • g z) :=
  (hp.prod h).comp (H := fun u => u.1 • u.2) (by fun_prop)

theorem scale (c : ℝ) :
    First l a y (fun i z => c • f i z) (fun z => c • g z) :=
  h.comp (H := fun u => c • u) (by fun_prop)

omit h

theorem const {p : ι → E} {q : E} (hp : Tendsto p l (𝓝 q)) :
    First l a y (fun i _ => p i) (fun _ => q) :=
  ⟨differentiableAt_const _,Eventually.of_forall fun _ => differentiableAt_const _,hp,
    by simp [tendsto_const_nhds]⟩

open Latitude.Slice

theorem measured [FiniteDimensional ℝ E] [l.NeBot] {n : ℕ}
    (hc : control l f (n+1+1)) (hp : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z)))
    (ha : Tendsto a l (𝓝 y)) : First l a y f g := by
  obtain ⟨hd,ht⟩ := Latitude.Slice.next hc hp
  have hj {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {F : ι → Label → W} {G : Label → W} {m : ℕ} (hf : control l F (m+1))
      (hg : Tendsto (fun i => F i y) l (𝓝 (G y))) :
      Tendsto (fun i => F i (a i)) l (𝓝 (G y)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := Metric.tendstoUniformlyOnFilter_iff.mp (local_limit hf y _ hg) ε hε
    exact ((tendsto_id.prodMk ha).eventually he).mono fun i hi => (dist_comm _ _).trans_lt hi
  exact ⟨hd _,hc.1.mono (fun i hi => hi.differentiable (by simp) _),
    hj hc (hp y),hj (lower hc) (ht y)⟩

theorem gradient [FiniteDimensional ℝ E] [l.NeBot] {n : ℕ}
    (hc : control l f (n+1+1+1)) (hp : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z)))
    (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun i => fderiv ℝ (f i)) (fderiv ℝ g) :=
  measured (lower hc) (Latitude.Slice.next hc hp).2 ha

end First
end Incoming
end Vacuum.Exterior
