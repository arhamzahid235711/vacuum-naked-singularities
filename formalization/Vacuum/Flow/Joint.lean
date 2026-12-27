module

public import Vacuum.Flow.Metric
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Joint time and angle derivatives from the two partial systems

The time derivative is read off the differential equation. The
angular derivative is the true variation, including along the cut.
The time variable can be differentiated once in this argument.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}

def row (v : E) (B : X →L[ℝ] E) :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coprod B

theorem row_apply (v : E) (B : X →L[ℝ] E) (p : ℝ × X) :
    row v B p = p.1 • v + B p.2 := rfl

def Rate (a b : ℝ) (S : Set X) (f w : ℝ → X → E) :=
  ∀ x ∈ S, ∀ t ∈ Icc a b,
    HasDerivWithinAt (fun r => f r x) (w t x) (Icc a b) t

structure Partials (a b : ℝ) (S : Set X) (f w : ℝ → X → E) : Prop where
  dt : Rate a b S f w
  dx : Active a b S f
  ct : ContinuousOn (Function.uncurry w) (strip a b S)
  cx : ContinuousOn (Function.uncurry (first f)) (strip a b S)

theorem Partials.total {z : ℝ × X} (h : Partials a b S f g) (hz : z ∈ interior (strip a b S)) :
    HasFDerivAt (Function.uncurry f) (row (g z.1 z.2) (fderiv ℝ (f z.1) z.2)) z := by
  let B := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (g t x)
  have hn := isOpen_interior.mem_nhds hz
  have hs := mem_interior_iff_mem_nhds.mp hz
  apply HasStrictFDerivAt.hasFDerivAt
  refine hasStrictFDerivAt_uncurry_coprod (f₁ := B) (f₂ := fun t => fderiv ℝ (f t)) ?_ ?_ ?_ ?_
  · filter_upwards [hn] with y hy
    have hm := interior_subset hy
    rw [strip,interior_prod_eq] at hy
    exact ((h.dt _ hm.2 _ hm.1).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hy.1)).hasFDerivAt
  · filter_upwards [hs] with y hy
    exact (h.dx _ hy.1 _ hy.2).self_of_nhds.hasFDerivAt
  · have ht : Continuous (fun u : E => ContinuousLinearMap.toSpanSingleton ℝ u) := by
      refine continuous_clm_apply.mpr fun r => ?_
      exact continuous_const.smul continuous_id
    exact ht.continuousAt.comp (h.ct.continuousAt hs)
  · exact (h.cx.continuousAt hs).snd

theorem Data.of_continuous {p : X → E} {P : ι → X → E} (hr : ContinuousOn p S)
    (ha : ∀ᶠ i in l, ContinuousOn (P i) S) (hc : TendstoUniformlyOn P p l S) :
    Data l S 0 P p := by
  have hm : MapsTo Prod.snd (strip 0 0 S) S := fun _ hz => hz.2
  exact Jets.zero.mpr ⟨hr.comp continuousOn_snd hm,
    ha.mono fun _ hi => hi.comp continuousOn_snd hm,(hc.comp Prod.snd).mono hm⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem Base.pair {W : ι → ℝ → X → V} {w : ℝ → X → V}
    (h : Base l a b S F f) (hg : Base l a b S W w) :
    Base l a b S (fun i t x => (F i t x,W i t x)) (fun t x => (f t x,w t x)) :=
  ⟨h.ref.prodMk hg.ref,(h.app.and hg.app).mono fun _ hi => hi.1.prodMk hi.2,
    Band.uniform_pair h.limit hg.limit⟩

def assemble (p : (E × (X →L[ℝ] E)) × E) : E × ((ℝ × X) →L[ℝ] E) :=
  (p.1.1,row p.2 p.1.2)

theorem assemble_cont [FiniteDimensional ℝ X] : Continuous (assemble (X := X) (E := E)) := by
  apply Continuous.prodMk continuous_fst.fst
  refine continuous_clm_apply.mpr fun u => ?_
  simp only [row_apply]
  exact (continuous_const.smul continuous_snd).add
    (continuous_fst.snd.clm_apply continuous_const)

theorem Partials.agree {T : Set (ℝ × X)} (h : Partials a b S f g)
    (ht : T ⊆ interior (strip a b S)) :
    Agree 0 0 T (fun _ z => assemble (first f z.1 z.2,g z.1 z.2))
      (fun _ => seed (Function.uncurry f)) := by
  intro _ _ z hz
  filter_upwards [isOpen_interior.mem_nhds (ht hz)] with p hp
  exact Prod.ext rfl (h.total hp).fderiv.symm

theorem Partials.active {T : Set (ℝ × X)} (h : Partials a b S f g)
    (ht : T ⊆ interior (strip a b S)) :
    Active 0 0 T (fun _ => Function.uncurry f) := by
  intro _ _ z hz
  filter_upwards [isOpen_interior.mem_nhds (ht hz)] with p hp
  exact (h.total hp).differentiableAt

theorem Jets.joint [FiniteDimensional ℝ X] {T : Set (ℝ × X)}
    (h : Jets l a b S (n+1) F f) (hg : Base l a b S G g) (hf : Rate a b S f g)
    (hF : ∀ᶠ i in l, Rate a b S (F i) (G i))
    (hc : IsCompact T) (ht : T ⊆ interior (strip a b S)) :
    Data l T 1 (fun i => Function.uncurry (F i)) (Function.uncurry f) := by
  obtain ⟨h0,h₁,h₂,h₃⟩ := Jets.succ.mp h
  have hs := ht.trans interior_subset
  have hr : Partials a b S f g := ⟨hf,h₁,hg.ref,h₃.base.ref⟩
  have ha : ∀ᶠ i in l, Partials a b S (F i) (G i) := by
    filter_upwards [hF,h₂,hg.app,h₃.base.app] with i hd hi ht' hx
    exact ⟨hd,hi,ht',hx⟩
  have hu := (Data.of_continuous h0.ref h0.app h0.limit).mono hs
  refine Jets.succ.mpr ⟨hu.base,hr.active ht,ha.mono fun _ h' => h'.active ht,?_⟩
  have hp := h₃.base.pair hg
  have hh := Geometry.compact_composition hc (hp.limit.mono hs)
    (hp.ref.mono hs) assemble (fun _ _ => assemble_cont.continuousAt)
  have hi := Data.of_continuous (assemble_cont.comp_continuousOn (hp.ref.mono hs))
    (hp.app.mono (fun _ hi => assemble_cont.comp_continuousOn (hi.mono hs))) hh
  exact hi.congr (hr.agree ht) (ha.mono fun _ hi => hi.agree ht)

end Vacuum.Flow
