module

public import Vacuum.Global.LocalExit
public import Vacuum.Global.PastChain

/-!
# Extension maximality from future null completeness (MS-5h)

The topology of the attached marked boundary appears in two explicit
conditions. Timelike past chains without interior endpoints have endpoints
on that boundary. The image contains a one-sided neighborhood at each
such point. These conditions are strictly local at the actual marking.
No event-horizon theorem or comparison of rough initial-value problems is
needed. Universality in a category is a separate comparison question.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

namespace Ambient
variable {Y J B : Type*} [TopologicalSpace Y] [TopologicalSpace B] (N : Ambient Y J)

/-- Only the indicated subclass of past-inextendible causal curves
is needed in the extension argument. -/
def PastEndpoints (attach : Y → B) (mark : Set B) : Prop :=
  ∀ γ, N.TimelikeChain γ → (¬ ∃ y, Tendsto γ atBot (𝓝 y)) →
    ∃ b ∈ mark, Tendsto (attach ∘ γ) atBot (𝓝 b)

/-- Every finite marked point has a full one-sided image neighborhood.
This definition does not require a uniform collar size. -/
def Collared (attach : Y → B) (mark : Set B) (V : Set Y) : Prop :=
  ∀ b ∈ mark, ∃ U ∈ 𝓝 b, attach ⁻¹' U ⊆ V

/-- Local compactness follows directly from the chart cover. -/
theorem local_compact (N : Ambient Y J) : WeaklyLocallyCompactSpace Y := by
  constructor
  intro y
  obtain ⟨j,hj⟩ := N.cover y
  let e := N.base j
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hj))
  refine ⟨e.symm '' closedBall (e y) r,
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hb), ?_⟩
  filter_upwards [e.open_source.mem_nhds hj, (e.continuousAt hj).preimage_mem_nhds
    (closedBall_mem_nhds (e y) hr)] with x hx hbx
  exact ⟨e x, hbx, e.left_inv hx⟩

/-- Every event follows some timelike chain from an actual marked
neighborhood. This implication is topological and uses no physical flow. -/
theorem reaches_image [T2Space Y] [SecondCountableTopology Y]
    {V : Set Y} {attach : Y → B} {mark : Set B}
    (hpast : N.PastEndpoints attach mark) (hcollar : Collared attach mark V)
    (step : ∀ σ, N.Straight σ → σ (-1) ∈ V → σ 0 ∈ V) :
    V = univ := by
  let : WeaklyLocallyCompactSpace Y := N.local_compact
  apply eq_univ_of_forall
  intro y
  obtain ⟨γ,hγ,hy,hno⟩ := N.past_chain y
  obtain ⟨b,hb,he⟩ := hpast γ hγ hno
  obtain ⟨U,hU,hsub⟩ := hcollar b hb
  have hneg : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := ((he.comp hneg).eventually hU).exists
  have hmem : γ (-(n:ℝ)) ∈ V := hsub hn
  clear hn
  induction n with
  | zero => simpa [hy] using hmem
  | succ n ih =>
    obtain ⟨σ,hs,hσ⟩ := hγ.2 n
    have ha : σ (-1) ∈ V := by
      rw [← hσ _ ⟨le_rfl, by norm_num⟩]
      simpa [sub_eq_add_neg, add_comm] using hmem
    apply ih
    simpa [← hσ _ ⟨by norm_num, le_rfl⟩] using step σ hs ha

end Ambient

namespace PhysicalAtlas
variable {X P I Y J B : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
  [T2Space P] [T2Space Y] [TopologicalSpace B]
  {A : PhysicalAtlas X P I} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}

/-- The physical orientation and metric are preserved in every ambient chart. -/
def IsometricImage (A : PhysicalAtlas X P I) (N : Ambient Y J)
    (φ : OpenPartialHomeomorph X Y) : Prop :=
  ∀ j, A.Comparison φ (N.base j) (N.data j)

theorem IsometricImage.step (h : A.IsometricImage N φ) (hNC : A.NC)
    {σ : ℝ → Y} (hs : N.Straight σ) (h₀ : σ (-1) ∈ φ.target) : σ 0 ∈ φ.target := by
  by_contra hno
  let P (t : ℝ) := σ t ∈ φ.target ∨ 0 < t
  have hopen : ∀ t ≥ (-1 : ℝ), P t → ∀ᶠ s in 𝓝[Ici (-1 : ℝ)] t, P s := by
    intro t ht hg
    by_cases ht' : 0 < t
    · exact ((eventually_gt_nhds ht').filter_mono nhdsWithin_le_nhds).mono
        (fun _ hpos => Or.inr hpos)
    have hm := (hs.germ ⟨ht,le_of_not_gt ht'⟩).1
    have hnear : ∀ᶠ s in 𝓝 t, σ s ∈ φ.target :=
      hm.preimage_mem_nhds (φ.open_target.mem_nhds (hg.resolve_right ht'))
    exact (hnear.filter_mono nhdsWithin_le_nhds).mono (fun _ hi => Or.inl hi)
  have hbad : ¬ P 0 := fun hg => hno (hg.resolve_right (lt_irrefl _))
  obtain ⟨t,ht,hout,hbefore⟩ :=
    first_failure P (Or.inl h₀) hbad (by norm_num) hopen
  obtain ⟨hc,j,u,hchart,hd,hu⟩ := hs.germ (Ioc_subset_Icc_self ht)
  let shift (s : ℝ) := t + s
  have hshift : shift 0 = t := add_zero _
  have hdiff : HasDerivAt shift 1 0 := (hasDerivAt_id' _).const_add t
  have hc' : ContinuousAt (σ ∘ shift) 0 := by
    apply ContinuousAt.comp _ hdiff.continuousAt
    rwa [hshift]
  have hprev : ∀ᶠ s in 𝓝[<] (0 : ℝ), (σ ∘ shift) s ∈ φ.target := by
    filter_upwards [Ico_mem_nhdsLT (show -1 - t < 0 by linarith [ht.1])] with s hsm
    have hst : t + s ∈ Ico (-1 : ℝ) t := by constructor <;> linarith [hsm.1,hsm.2]
    exact (hbefore _ hst).resolve_right (not_lt.mpr (hst.2.le.trans ht.2))
  have hvel := hd.scomp_of_eq 0 hdiff hshift.symm
  rw [one_smul] at hvel
  exact hout (Or.inl ((h j).no_timelike_exit (γ := σ ∘ shift) hNC hchart
    (fun _ hm => (N.regular _ _ hm).toRegularAt)
    (congrArg σ hshift) hc' hprev hvel hu))

/-- **MS-5h.** Every time-oriented C² isometric image of a smooth
future-null-complete physical spacetime in a collared C¹ extension with
the indicated past endpoint property is the entire extension interior.
The chart inverse then gives an actual preimage for every ambient event. -/
theorem IsometricImage.surjective [SecondCountableTopology Y]
    (h : A.IsometricImage N φ) (hNC : A.NC)
    {attach : Y → B} {mark : Set B}
    (hpast : N.PastEndpoints attach mark) (hcollar : Ambient.Collared attach mark φ.target) :
    Function.Surjective φ := by
  have he := N.reaches_image hpast hcollar (fun _ => h.step hNC)
  intro y
  exact ⟨φ.symm y, φ.right_inv (he.symm ▸ mem_univ y)⟩

end PhysicalAtlas
end Vacuum.Global
