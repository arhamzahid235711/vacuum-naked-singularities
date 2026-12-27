module

public import Vacuum.Flow.Family
public import Vacuum.Band.Nonlinear

/-!
# Continuous time, differentiable state

The differential in this file acts at fixed optical time. This
excludes any differentiation across the rough front.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} {U : Set X} {S : Set E} {a b r ε : ℝ} {K L : ℝ≥0}
  {u v : ℝ → X → E} {f g : ℝ → E → E} {p q : X → E}
variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → E → E} {P : ι → X → E}
    {Y : ι → ℝ → X → E}

def D (f : ℝ → E → E) (t : ℝ) := fderiv ℝ (f t)

structure Field (a b : ℝ) (S : Set E) (f : ℝ → E → E) : Prop where
  cont : ContinuousOn (Function.uncurry f) (strip a b S)
  diff : ∀ t ∈ Icc a b, ∀ y ∈ S, DifferentiableAt ℝ (f t) y
  dcont : ContinuousOn (Function.uncurry (D f)) (strip a b S)

theorem Field.lip (h : Field a b S f) (hc : IsCompact S) (hs : Convex ℝ S) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (f t) S := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn h.dcont
  refine ⟨⟨|K|,abs_nonneg _⟩,fun t ht => hs.lipschitzOnWith_of_nnNorm_fderiv_le
    (h.diff t ht) (fun y hy => ?_)⟩
  exact (hK (t,y) ⟨ht,hy⟩).trans (le_abs_self K)

theorem Bunch.near (h : Bunch a b U S f p u) (hl : ∀ t ∈ Icc a b,
    LipschitzOnWith K (f t) S) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (u t x) (u t y) ≤ factor K (b-a) * dist (p x) (p y) :=
  (h.solution _ hx).compare (h.solution _ hy) (fun _ h' => h.mem h' hx)
    (fun _ h' => h.mem h' hy) hl dist_nonneg
    (by rw [h.initial x hx,h.initial y hy]) (by simp) t ht

theorem Bunch.cont [TopologicalSpace X] (h : Bunch a b U S f p u)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) S) (hp : ContinuousOn p U) :
    ContinuousOn (Function.uncurry u) (strip a b U) := by
  intro z hz
  have ha : ContinuousOn (fun w : ℝ × X => p w.2) (strip a b U) :=
    hp.comp continuousOn_snd (fun _ h' => h'.2)
  have hb : ContinuousOn (fun w : ℝ × X => u w.1 z.2) (strip a b U) :=
    (h.solution z.2 hz.2).cont.comp continuousOn_fst (fun _ h' => h'.1)
  have ht := tendsto_iff_dist_tendsto_zero.mp (ha z hz)
  have hs := tendsto_iff_dist_tendsto_zero.mp (hb z hz)
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc := (ht.const_mul (factor K (b-a))).add hs
  simp only [mul_zero,add_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (dist_triangle (u w.1 w.2) (u w.1 z.2) _).trans
    (add_le_add_left (h.near hl hw.2 hz.2 hw.1) _)

def Uniform (l : Filter ι) (a b : ℝ) (S : Set E) (F : ι → ℝ → E → E)
    (f : ℝ → E → E) := TendstoUniformlyOn (fun i => Function.uncurry (F i))
      (Function.uncurry f) l (strip a b S)

structure Converges (l : Filter ι) (a b : ℝ) (S : Set E) (F : ι → ℝ → E → E)
    (f : ℝ → E → E) : Prop where
  ref : Field a b S f
  app : ∀ᶠ i in l, Field a b S (F i)
  value : Uniform l a b S F f
  derivative : TendstoUniformlyOn (fun i => Function.uncurry (D (F i)))
    (Function.uncurry (D f)) l (strip a b S)

theorem Converges.bounds (h : Converges l a b S F f) (hc : IsCompact S) (hs : Convex ℝ S) :
    ∃ L K : ℝ≥0, (∀ t ∈ Icc a b, LipschitzOnWith K (f t) S) ∧
      (∀ᶠ i in l, ∀ t ∈ Icc a b, LipschitzOnWith K (F i t) S) ∧
      ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ y ∈ S, ‖F i t y‖ ≤ L := by
  have hk : IsCompact (strip a b S) := isCompact_Icc.prod hc
  obtain ⟨L,hL,_,hB⟩ := Band.range_bound hk h.ref.cont h.value
  obtain ⟨K,hK,hk,hk'⟩ := Band.range_bound hk h.ref.dcont h.derivative
  refine ⟨⟨L,hL.le⟩,⟨K,hK.le⟩,fun t ht => hs.lipschitzOnWith_of_nnNorm_fderiv_le
    (h.ref.diff t ht) (fun y hy => hk (t,y) ⟨ht,hy⟩),?_,?_⟩
  · filter_upwards [h.app,hk'] with i hi hKi t ht
    exact hs.lipschitzOnWith_of_nnNorm_fderiv_le (hi.diff t ht)
      (fun y hy => hKi (t,y) ⟨ht,hy⟩)
  · filter_upwards [hB] with i hi t ht y hy
    exact hi (t,y) ⟨ht,hy⟩

/-- A strict margin is only required for the limiting rays. -/
theorem Converges.solve [TopologicalSpace X] [CompleteSpace E]
    (h : Converges l a b S F f) (hc : IsCompact S) (hs : Convex ℝ S)
    (hab : a ≤ b) (hu : Bunch a b U S f p u)
    (hU : IsCompact U) (h0 : ContinuousOn p U)
    (hm : MapsTo (Function.uncurry u) (strip a b U) (interior S))
    (hp : TendstoUniformlyOn P p l U) :
    ∃ Y : ι → ℝ → X → E, (∀ᶠ i in l, Bunch a b U S (F i) (P i) (Y i)) ∧
      TendstoUniformlyOn (fun i => Function.uncurry (Y i))
        (Function.uncurry u) l (strip a b U) := by
  obtain ⟨L,K,hl,hi,hb⟩ := h.bounds hc hs
  obtain ⟨r,hr,hs'⟩ := ((isCompact_Icc.prod hU).image_of_continuousOn
    (hu.cont hl h0)).exists_cthickening_subset_open isOpen_interior hm.image_subset
  exact hu.stable hab hr (fun _ hz =>
    (closedBall_subset_cthickening (mem_image_of_mem _ hz) r).trans
      (hs'.trans interior_subset))
    (h.app.mono fun _ h' => h'.cont) hb hi hp h.value

end Vacuum.Flow
