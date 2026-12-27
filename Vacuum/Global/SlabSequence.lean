module

public import Vacuum.Global.SlabExit

/-!
# Ordered joining cuts and all-direction future completeness

Each cut separating successive stages has a local differentiable defining
function with nonnegative directional derivative in every future null
direction. This includes optical interfaces, with equality permitted, as
well as spacelike seams. Away from a cut the function may be constant.
The finite sequence of compactified slabs can have different clocks,
factors and estimates, with no uniform bound over a family of spacetimes.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- Interval induction retaining the two time bounds in every step. -/
theorem propagate_on {a b : ℝ} (hab : a ≤ b) (P : ℝ → Prop) (ha : P a)
    (h : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] t,
      ∀ x y : ℝ, x ≤ y → Icc x y ⊆ U → P x → P y) :
    P b := by
  have hp : b-a ≤ b-a → P (a+(b-a)) := by
    refine propagate_interval (t := b-a) (fun r => r ≤ b-a → P (a+r))
      (sub_nonneg.mpr hab) (by intro _; simpa using ha) ?_
    intro t ht
    have h₀ : a+t ∈ Icc a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    obtain ⟨U,hU,hs⟩ := h _ h₀
    obtain ⟨V,ho,hV,hsub⟩ := mem_nhdsWithin.mp hU
    refine ⟨(fun r => a+r) ⁻¹' V, ho.preimage (continuous_const.add continuous_id), hV, ?_⟩
    intro x y hx hxy hV' hpx hy
    apply hs _ _ (add_le_add_right hxy a) _ (hpx (hxy.trans hy))
    intro z hz
    have hm : z-a ∈ Icc x y := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hv : a + (z-a) ∈ V := hV' hm
    exact hsub ⟨by simpa using hv,⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
  simpa using hp le_rfl

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- A region defined on the closed future side of a cut, including the
possibility of gliding along the cut for a positive amount of time. -/
def ForwardCut (V : Set X) : Prop :=
  ∀ x : X, ∃ (i : I) (F : R4 → ℝ), ∀ᶠ y in 𝓝 x,
    y ∈ (A.base i).source ∧ (y ∈ V ↔ 0 ≤ F (A.base i y)) ∧
    DifferentiableAt ℝ F (A.base i y) ∧
    ∀ v, (A.data i).null (A.base i y) v → 0 ≤ fderiv ℝ F (A.base i y) v

variable {A}

/-- The pointwise condition precludes returning from the future side. -/
theorem ForwardCut.no_return {V : Set X} (hV : A.ForwardCut V)
    {S : Set ℝ} {f : ℝ → P} (hf : A.Geodesic S f) (hn : ∀ t ∈ S, A.Null (f t))
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (ha : A.π (f a) ∈ V) : A.π (f b) ∈ V := by
  refine propagate_on hab (fun t => A.π (f t) ∈ V) ha ?_
  intro t ht
  obtain ⟨i,F,hg⟩ := hV (A.π (f t))
  have hc : ContinuousWithinAt (A.π ∘ f) (Icc a b) t :=
    A.continuous_projection.continuousAt.comp_continuousWithinAt ((hf.cont t (hsub ht)).mono hsub)
  let U := {u | u ∈ Icc a b ∧ A.π (f u) ∈ (A.base i).source ∧
    (A.π (f u) ∈ V ↔ 0 ≤ F (A.base i (A.π (f u)))) ∧
    DifferentiableAt ℝ F (A.base i (A.π (f u))) ∧
    ∀ v, (A.data i).null (A.base i (A.π (f u))) v → 0 ≤ fderiv ℝ F (A.base i (A.π (f u))) v}
  refine ⟨U,Filter.Eventually.and eventually_mem_nhdsWithin (hc.tendsto.eventually hg),?_⟩
  intro x y hxy hU hx
  let z := A.base i ∘ A.π ∘ f
  let w (s : ℝ) := fderiv ℝ F (z s) (A.bundle i (f s)).2
  have htime : Icc x y ⊆ S := fun t ht => hsub (hU ht).1
  have hd (u : ℝ) (hu : u ∈ Icc x y) :
      HasDerivWithinAt (F ∘ z) (w u) (Icc x y) u ∧ 0 ≤ w u := by
    have hm := hU hu
    have hi := (A.source i (f u)).mpr hm.2.1
    have hdF : DifferentiableAt ℝ F (z u) := hm.2.2.2.1
    exact ⟨hdF.hasFDerivAt.comp_hasDerivWithinAt (f := z) u
      ((hf.position i u (htime hu) hi).mono htime),
      hm.2.2.2.2 _ ((A.null_iff hi).mp (hn u (htime hu)))⟩
  have hm : MonotoneOn (F ∘ z) (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := w) (convex_Icc x y)
      (fun u hu => (hd u hu).1.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).1.mono interior_subset)
      (fun u hu => (hd u (interior_subset hu)).2)
  have hl := left_mem_Icc.mpr hxy
  have hr := right_mem_Icc.mpr hxy
  exact (hU hr).2.2.1.mpr (((hU hl).2.2.1.mp hx).trans (hm hl hr hxy))

/-- A finite list of successive slabs. The labels need not be attained
and each sublevel may use its own compactification charts. -/
structure SlabSequence (A : PhysicalAtlas X P I) where
  stage : X → ℕ
  last : ℕ
  bound : ∀ x, stage x ≤ last
  future : ∀ k : ℕ, A.ForwardCut {x | k ≤ stage x}
  slab : ℕ → Slab A
  covers : ∀ x, (slab (stage x)).covers x

namespace SlabSequence
variable (R : SlabSequence A)

theorem final_stage {b : ℝ} (hb : 0 < b) {f : ℝ → P}
    (hf : A.Geodesic (Ico 0 b) f) (hn : ∀ t ∈ Ico (0 : ℝ) b, A.Null (f t)) :
    ∃ n, ∀ᶠ t in 𝓝[<] b, R.stage (A.π (f t)) = n := by
  let z (t : ℝ) := R.stage (A.π (f t))
  let S := z '' Ico 0 b
  have hfin : S.Finite := (finite_Iic R.last).subset (by
    rintro _ ⟨t,_,rfl⟩
    exact R.bound _)
  have hne : S.Nonempty := ⟨z 0,0,left_mem_Ico.mpr hb,rfl⟩
  obtain ⟨n,⟨a,ha,rfl⟩,hmax⟩ := S.exists_max_image id hfin hne
  refine ⟨z a,?_⟩
  filter_upwards [Ico_mem_nhdsLT ha.2] with t ht
  have ht' : t ∈ Ico (0 : ℝ) b := ⟨ha.1.trans ht.1,ht.2⟩
  have hsub : Icc a t ⊆ Ico 0 b :=
    fun _ hu => ⟨ha.1.trans hu.1,hu.2.trans_lt ht.2⟩
  exact le_antisymm (hmax _ (mem_image_of_mem _ ht'))
    ((R.future (z a)).no_return hf hn ht.1 hsub (show z a ≤ z a from le_rfl))

include R in
/-- **Finite-slab completeness theorem.** Every future null tangent,
with arbitrary positive normalization and at every physical starting
event, has an affine geodesic on the whole future half-line. -/
theorem nc [T2Space P] : A.NC := by
  apply nc_of_no_finite_escape
  intro b hb f hn hf
  have hnull (t : ℝ) (ht : t ∈ Ico (0 : ℝ) b) :=
    hf.preserves_null isPreconnected_Ico (left_mem_Ico.mpr hb) hn ht
  obtain ⟨n,hfinal⟩ := R.final_stage hb hf hnull
  apply (R.slab n).no_escape hb hn hf
  filter_upwards [hfinal] with t ht
  rw [← ht]
  exact R.covers _

end SlabSequence
end PhysicalAtlas
end Vacuum.Global
