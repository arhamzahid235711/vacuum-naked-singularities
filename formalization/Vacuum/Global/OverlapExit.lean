module

public import Vacuum.Global.OverlapCharts
public import Vacuum.Global.JoinedFuture

/-!
# Regular comparison by timelike exit on a closed overlap

If a common open isometry has no pair of corresponding boundary
points, one need not first prove that a glued spacetime admits a
Cauchy surface. Each competitor chart gives the needed exit test
directly. The past attachment is used on the competitor alone.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

namespace Ambient
variable {Y J : Type*} [TopologicalSpace Y] (N : Ambient Y J)

def TimelikeClosed (V : Set Y) : Prop :=
  ∀ (q : Y) (j : J), q ∈ (N.base j).source →
    ∀ γ : ℝ → Y, γ 0 = q → ContinuousAt γ 0 → (∀ᶠ t in 𝓝[<] (0:ℝ), γ t ∈ V) →
      ∀ u, HasDerivAt (N.base j ∘ γ) u 0 → (N.data j).timelike (N.base j q) u → q ∈ V

theorem TimelikeClosed.step {N : Ambient Y J} {V : Set Y} (h : N.TimelikeClosed V)
    (ho : IsOpen V) {σ : ℝ → Y} (hs : N.Straight σ) (h₀ : σ (-1) ∈ V) : σ 0 ∈ V := by
  by_contra hno
  let P (t : ℝ) := σ t ∈ V ∨ 0 < t
  have hopen : ∀ t ≥ (-1 : ℝ), P t → ∀ᶠ s in 𝓝[Ici (-1 : ℝ)] t, P s := by
    intro t ht hg
    by_cases ht' : 0 < t
    · exact ((eventually_gt_nhds ht').filter_mono nhdsWithin_le_nhds).mono
        (fun _ hpos => Or.inr hpos)
    have hm := (hs.germ ⟨ht,le_of_not_gt ht'⟩).1
    have hnear : ∀ᶠ s in 𝓝 t, σ s ∈ V :=
      hm.preimage_mem_nhds (ho.mem_nhds (hg.resolve_right ht'))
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
  have hprev : ∀ᶠ s in 𝓝[<] (0:ℝ), (σ ∘ shift) s ∈ V := by
    filter_upwards [Ioo_mem_nhdsLT (show -1 - t < 0 by linarith [ht.1])] with s hsm
    have hst : t + s ∈ Ico (-1 : ℝ) t := by constructor <;> linarith [hsm.1,hsm.2]
    exact (hbefore _ hst).resolve_right (not_lt.mpr (hst.2.le.trans ht.2))
  have hvel := hd.scomp_of_eq 0 hdiff hshift.symm
  rw [one_smul] at hvel
  exact hout (Or.inl (h _ j hchart (σ ∘ shift) (congrArg σ hshift) hc' hprev u hvel hu))

end Ambient

namespace PhysicalAtlas
open OverlapSpace
variable {X P I Y J B : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace Y] [T2Space P] [T2Space X] [T2Space Y] [TopologicalSpace B]
    {A : PhysicalAtlas X P I} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}

/-- Every timelike first exit in the competitor would give one in
a Hausdorff chart of the auxiliary gluing. -/
theorem Overlap.timelike_closed (h : A.Overlap N φ)
    (hc : IsClosed (overlapGraph φ)) (hNC : A.NC) : N.TimelikeClosed φ.target := by
  intro q j hq γ hγ hcont hprev u hvel hu
  let : Nonempty Y := ⟨q⟩
  obtain ⟨s,hs⟩ := hprev.exists
  let : Nonempty X := ⟨φ.symm (γ s)⟩
  let : T2Space (OverlapSpace φ) := hausdorff hc
  apply (right_in_left φ).mp
  let Γ := right φ ∘ γ
  have hΓ : Γ 0 = right φ q := congrArg (right φ) hγ
  have hC : ContinuousAt Γ 0 :=
    ((right φ).continuousAt (right_mem φ _)).comp hcont
  have hP : ∀ᶠ t in 𝓝[<] (0:ℝ), Γ t ∈ (left φ).target :=
    hprev.mono fun _ he => (right_in_left φ).mpr he
  have hd : HasDerivAt (through φ (N.base j) ∘ Γ) u 0 := by
    apply hvel.congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => through_apply φ _ _
  have ht : (N.data j).timelike (through φ (N.base j) (right φ q)) u := by
    rwa [through_apply]
  exact (h.comparison j).no_timelike_exit hNC (through_mem φ hq)
    (fun _ he => (N.regular _ _ (through_target φ _ he)).toRegularAt) hΓ hC hP hd ht

theorem Overlap.covers [SecondCountableTopology Y] (h : A.Overlap N φ)
    (hc : IsClosed (overlapGraph φ)) (hNC : A.NC)
    {attach : Y → B} {mark : Set B} (hp : N.PastEndpoints attach mark)
    (hv : Ambient.Collared attach mark φ.target) : φ.target = univ :=
  N.reaches_image hp hv (fun _ hs => (h.timelike_closed hc hNC).step φ.open_target hs)

/-- Coverage of every regular competitor once the no-pair part of
spacelike comparison and the common collar are available. -/
theorem Joined.covers [SecondCountableTopology Y] [FirstCountableTopology X]
    {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace W]
    [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (D : A.Joined Y₁ Y₂ W) (h : A.Overlap N φ) (hn : NoBoundaryPair φ)
    {attach : Y → B} {mark : Set B} (hp : N.PastEndpoints attach mark)
    (hv : Ambient.Collared attach mark φ.target) : φ.target = univ :=
  h.covers hn.closed D.nc hp hv

end PhysicalAtlas
end Vacuum.Global
