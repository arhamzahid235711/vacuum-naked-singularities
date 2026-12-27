module

public import Vacuum.Global.DiamondShrink

/-!
# An auxiliary closed order respecting all local temporal tests

The given causal order need only contain the causal links; in particular
it need not coincide with their closure. For the partial comparison, keep
precisely those pairs that respect every local test on every open set
containing the original diamond. The original order is still used for
compact containment and the past endpoint property.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I} (R : M.DiamondOrder)

def tests (x y : X) : Prop :=
  R.rel x y ∧ ∀ W L, M.LocalLevel W L → R.between x y ⊆ W → 0 < L y → L y ≤ L x

variable {R} {x y z : X}

theorem tests.trans (h : R.tests x y) (k : R.tests y z) : R.tests x z := by
  refine ⟨R.trans h.1 k.1,?_⟩
  intro W L hl hw hz
  have hy := k.2 W L hl ((interval_right h.1).trans hw) hz
  exact hy.trans (h.2 W L hl ((interval_left k.1).trans hw) (hz.trans_le hy))

theorem link_tests (R : M.DiamondOrder) (h : M.Link x y) : R.tests x y := by
  induction h with
  | refl x => exact ⟨R.contains (.refl x),fun _ _ _ _ _ => le_rfl⟩
  | trans _ _ h k => exact h.trans k
  | @segment γ s t hst hc =>
    refine ⟨R.contains (.segment hst hc),fun W L hl hw hp => hl.arc hst hc ?_ hp⟩
    intro u hu
    exact hw ⟨R.contains (.segment hu.1 fun v hv => hc v ⟨hv.1,hv.2.trans hu.2⟩),
      R.contains (.segment hu.2 fun v hv => hc v ⟨hu.1.trans hv.1,hv.2⟩)⟩

variable [T2Space X]

theorem tests_closed (R : M.DiamondOrder) : IsClosed {q : X × X | R.tests q.1 q.2} := by
  apply isClosed_iff_frequently.mpr
  rintro ⟨x,y⟩ h
  have he : R.rel x y := R.closed.mem_of_frequently_of_tendsto
    (h.mono fun _ hv => hv.1) tendsto_id
  refine ⟨he,?_⟩
  intro W L hl hw hp
  have hx : x ∈ W := hw ⟨R.contains (.refl x),he⟩
  have hy : y ∈ W := hw ⟨he,R.contains (.refl y)⟩
  have h₁ := (hl.2.1.continuousAt (hl.1.mem_nhds hx)).comp
    (continuousAt_fst (p := (x,y)))
  have h₂ := (hl.2.1.continuousAt (hl.1.mem_nhds hy)).comp
    (continuousAt_snd (p := (x,y)))
  by_contra! hbad
  have hlt : ∀ᶠ z in 𝓝 (x,y), L z.1 < L z.2 :=
    (h₁.tendsto.eventually_lt h₂.tendsto hbad)
  obtain ⟨z,hz,hw',hp',hl'⟩ := (h.and_eventually ((contains_near hl.1 hw).and
    ((h₂.tendsto.eventually (eventually_gt_nhds hp)).and hlt))).exists
  exact hl'.not_ge (hz.2 W L hl hw' hp')

def refined (R : M.DiamondOrder) : M.DiamondOrder where
  rel := R.tests
  contains := R.link_tests
  trans := fun h k => h.trans k
  antisymm := fun h k => R.antisymm h.1 k.1
  compact := by
    intro x y
    have hx := R.tests_closed.preimage (continuous_const (y := x) |>.prodMk continuous_id)
    have hy := R.tests_closed.preimage (continuous_id.prodMk (continuous_const (y := y)))
    exact (R.compact x y).of_isClosed_subset (hx.inter hy) fun _ h => ⟨h.1.1,h.2.1⟩

theorem refinement (h : R.refined.rel x y) : R.rel x y := h.1

theorem Past.refine {V : Set X} (h : R.Past V) : R.refined.Past V :=
  fun _ _ hy hr => h _ _ hy (refinement hr)

theorem compact_refine {V : Set X} (hk : ∀ q, IsCompact (R.missing V q)) (ho : IsOpen V)
    (q : X) : IsCompact (R.refined.missing V q) :=
  (hk q).of_isClosed_subset ((R.refined.past_closed q).inter ho.isClosed_compl)
    fun _ h => ⟨refinement h.1,h.2⟩

end Vacuum.Global.Ambient.DiamondOrder
