module

public import Vacuum.Exterior.Pinching

/-!
Second jets of angular changes of marking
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

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}
  {a : ι → Label} {x : Label} {f : ι → Label → E} {g : Label → E}

theorem First.chain {v : ι → Angular.One} {w : Angular.One} {y : Label}
    (h : First l (fun i => v i (a i)) (w y) f g) (k : First l a y v w) :
    First l a y (fun i => f i ∘ v i) (g ∘ w) := by
  refine ⟨h.here.comp _ k.here,
    (h.there.and k.there).mono fun i hi => hi.1.comp _ hi.2,h.val,?_⟩
  have hc : Continuous (fun p : (Label →L[ℝ] E) × (Label →L[ℝ] Label) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  rw [fderiv_comp _ h.here k.here]
  refine (hc.continuousAt.tendsto.comp (h.der.prodMk_nhds k.der)).congr' ?_
  filter_upwards [h.there,k.there] with i hf hv
  exact (fderiv_comp _ hf hv).symm

structure Second (l : Filter ι) (x : Label) (f : ι → Label → E) (g : Label → E) : Prop where
  here : ContDiffAt ℝ 2 g x
  there : ∀ᶠ i in l, ContDiffAt ℝ 2 (f i) x
  val : Tendsto (fun i => f i x) l (𝓝 (g x))
  der : First l (fun _ => x) x (fun i => fderiv ℝ (f i)) (fderiv ℝ g)

namespace Second
variable (h : Second l x f g)
include h

theorem first : First l (fun _ => x) x f g :=
  ⟨h.here.differentiableAt (by norm_num),
    h.there.mono fun _ hi => hi.differentiableAt (by norm_num),h.val,h.der.val⟩

theorem congr {p : ι → Label → E} {q : Label → E}
    (hp : ∀ᶠ i in l, p i =ᶠ[𝓝 x] f i) (hq : q =ᶠ[𝓝 x] g) : Second l x p q :=
  ⟨h.here.congr_of_eventuallyEq hq,
    (h.there.and hp).mono fun _ hi => hi.1.congr_of_eventuallyEq hi.2,
    (h.first.congr hp hq).val,
    h.der.congr (hp.mono fun _ he => he.fderiv) hq.fderiv⟩

theorem compose {φ : E → F} (hp : ContDiffAt ℝ 2 φ (g x)) :
    Second l x (fun i => φ ∘ f i) (φ ∘ g) := by
  have ht := h.val.eventually (hp.eventually (by simp))
  refine ⟨hp.comp x h.here,
    (ht.and h.there).mono fun i hi => hi.1.comp x hi.2,
    hp.continuousAt.tendsto.comp h.val,?_⟩
  have hd := h.first.comp (hp.fderiv_right (m := 1) (by norm_num))
  have hc := (hd.prod h.der).comp (H := fun p => p.1.comp p.2)
    (contDiffAt_fst.clm_comp contDiffAt_snd)
  refine hc.congr ?_ ?_
  · filter_upwards [ht,h.there] with i hi hi'
    filter_upwards [hi'.eventually (by simp),
      hi'.continuousAt.eventually (hi.eventually (by simp))] with y hy hy'
    exact fderiv_comp _ (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  filter_upwards [h.here.eventually (by simp),
    h.here.continuousAt.eventually (hp.eventually (by simp))] with y hy hy'
  exact fderiv_comp _ (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
end Second

theorem Second.pre {v : Angular.One} (h : Second l (v x) f g) (hv : ContDiffAt ℝ 2 v x) :
    Second l x (fun i => f i ∘ v) (g ∘ v) := by
  have hv' := hv.differentiableAt (by norm_num)
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : First l (fun _ => x) x (fun _ => v) v :=
    ⟨hv',Eventually.of_forall fun _ => hv',tendsto_const_nhds,tendsto_const_nhds⟩
  have hf : First l (fun _ => x) x (fun _ => fderiv ℝ v) (fderiv ℝ v) :=
    ⟨hd,Eventually.of_forall fun _ => hd,tendsto_const_nhds,tendsto_const_nhds⟩
  refine ⟨h.here.comp x hv,h.there.mono fun i hi => hi.comp x hv,h.val,?_⟩
  have ht := ((h.der.chain hc).prod hf).comp (H := fun p => p.1.comp p.2)
    (contDiffAt_fst.clm_comp contDiffAt_snd)
  refine ht.congr ?_ ?_
  · filter_upwards [h.there] with i hi
    filter_upwards [hv.eventually (by simp),
      hv.continuousAt.eventually (hi.eventually (by simp))] with y hy hy'
    exact fderiv_comp _ (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  filter_upwards [hv.eventually (by simp),
    hv.continuousAt.eventually (h.here.eventually (by simp))] with y hy hy'
  exact fderiv_comp _ (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))

theorem Second.bound (hg : ContDiffAt ℝ 2 g x) {m : ι → ℝ} (hm : Tendsto m l (𝓝 0))
    (h : ∀ᶠ i in l, ContDiffAt ℝ 2 (f i) x ∧
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f i - g) x‖ ≤ m i) : Second l x f g := by
  have ht (k : ℕ) (hk : k ≤ 2) :
      Tendsto (fun i => ‖iteratedFDeriv ℝ k (f i - g) x‖) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.mono fun i hi => hi.2 k hk) hm
  have hd {v : Label → E} (hv : ContDiffAt ℝ 2 v x) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ⟨hg,h.mono fun _ hi => hi.1,?_,hd hg,h.mono (fun _ hi => hd hi.1),?_,?_⟩
  · rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using ht 0 (by decide)
  · rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
    refine (ht 1 (by decide)).congr' ?_
    filter_upwards [h] with i hi
    rw [norm_iteratedFDeriv_one,fderiv_sub (hi.1.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num))]
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  refine (ht 2 (by decide)).congr' ?_
  filter_upwards [h] with i hi
  have he : fderiv ℝ (f i - g) =ᶠ[𝓝 x] fderiv ℝ (f i) - fderiv ℝ g := by
    filter_upwards [hi.1.eventually (by simp),hg.eventually (by simp)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,he.fderiv_eq,
    fderiv_sub (hd hi.1) (hd hg)]

end Incoming
end Vacuum.Exterior
