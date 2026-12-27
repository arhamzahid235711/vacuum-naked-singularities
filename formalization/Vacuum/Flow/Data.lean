module

public import Vacuum.Flow.Lift

/-!
# Data on the initial face

The angular norm of the initial variation has to be common for
all late approximants. Compactness and convergence of the given jets
supply that constant.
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

variable {K L : Set X} {S : Set E} {f : ℝ → E → E} {F : ι → ℝ → E → E}
  {p : X → E} {P : ι → X → E} {y : ℝ → X → E} {Z : ι → ℝ → X → E}

abbrev Data (l : Filter ι) (K : Set X) (n : ℕ) (P : ι → X → E) (p : X → E) :=
  Jets l 0 0 K n (fun i _ => P i) (fun _ => p)

theorem Data.values (h : Data l K n P p) :
    ContinuousOn p K ∧ (∀ᶠ i in l, ContinuousOn (P i) K) ∧ TendstoUniformlyOn P p l K := by
  have hm : MapsTo (fun x : X => ((0:ℝ),x)) K (strip 0 0 K) :=
    fun _ hx => ⟨⟨le_rfl,le_rfl⟩,hx⟩
  have hc : ContinuousOn (fun x : X => ((0:ℝ),x)) K := continuousOn_const.prodMk continuousOn_id
  exact ⟨h.base.ref.comp hc hm,h.base.app.mono fun _ hi => hi.comp hc hm,
    (h.base.limit.comp (fun x : X => ((0:ℝ),x))).mono hm⟩

theorem Data.diff (h : Data l K (n+1) P p) :
    (∀ x ∈ K, DifferentiableAt ℝ p x) ∧ ∀ᶠ i in l, ∀ x ∈ K, DifferentiableAt ℝ (P i) x := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl,le_rfl⟩
  obtain ⟨_,hr,hi,_⟩ := Jets.succ.mp h
  exact ⟨fun x hx => (hr 0 hz x hx).self_of_nhds,
    hi.mono fun _ hh x hx => (hh 0 hz x hx).self_of_nhds⟩

theorem Data.next (h : Data l K (n+1) P p) :
    Data l K n (fun i => seed (P i)) (seed p) := h.lower

theorem Data.bound (h : Data l K (n+1) P p) (hc : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ K, ‖fderiv ℝ p x‖ ≤ R) ∧
      ∀ᶠ i in l, ∀ x ∈ K, ‖fderiv ℝ (P i) x‖ ≤ R := by
  have hJ := h.next.values
  obtain ⟨R,hR,hr,ha⟩ := Band.range_bound hc hJ.1 hJ.2.2
  exact ⟨R,hR,fun x hx => (norm_snd_le (seed p x)).trans (hr _ hx),
    ha.mono fun i hi x hx => (norm_snd_le (seed (P i) x)).trans (hi x hx)⟩

theorem Bunch.base (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S)
    (hs : Convex ℝ S) (hf : Converges l a b S F f) (hp : Data l K n P p)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i)) :
    Base l a b K Z y := by
  obtain ⟨_,_,hr,hi,_⟩ := hf.bounds hc hs
  obtain ⟨h0,h1,h2⟩ := hp.values
  refine ⟨h.cont hr h0,?_,h.uniform hab hz hi h2 hf.value⟩
  filter_upwards [hz,hi,h1] with i hi hi' he
  exact hi.cont hi' he

end Vacuum.Flow
