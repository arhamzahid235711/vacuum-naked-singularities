module

public import Vacuum.Global.AmbientImage
public import Vacuum.Global.OuterControl

/-!
# The conformal first-exit obstruction (MS-R3)

An ambient timelike arc of finite parameter cannot escape through the
compactified edge if the indicated first derivative frame estimates hold
on its final physical portion. Charts may vary with the point. There is
no limit-curve assertion and no regularity requirement on x = 1.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Ambient X I) (T Ω : X → ℝ)

/-- Pointwise form of the geometric control. Uniformity is required
only for the constants C and M, and the scalars agree on germs. -/
def Controlled (C M : ℝ) (p : X) : Prop :=
  ∃ i D S R, p ∈ (A.base i).source ∧
    ConformalJet (A.data i) D R (A.base i p) ∧
    T =ᶠ[𝓝 p] S ∘ A.base i ∧ Ω =ᶠ[𝓝 p] R ∘ A.base i ∧
    TimelikeControlAt D S R (A.base i p) C M

/-- The concrete version using the physical-side tetrad on the outer
negative-side strip. C may depend on a fixed u margin. -/
def Outer (C : ℝ) (p : X) : Prop :=
  ∃ i D, p ∈ (A.base i).source ∧
    ConformalJet (A.data i) D outerFactor (A.base i p) ∧
    T =ᶠ[𝓝 p] outerTime ∘ A.base i ∧ Ω =ᶠ[𝓝 p] outerFactor ∘ A.base i ∧
    A.base i p 0 ≤ 0 ∧ A.base i p 1 ≤ 1 ∧ ∃ F : OuterFrame D (A.base i p), Nonempty (F.Germ C)

variable {A T Ω} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}
  {σ : ℝ → Y} {C M K η B t b : ℝ} {p : X} {j : J}

theorem Outer.controlled (h : A.Outer T Ω C p) :
    A.Controlled T Ω (max 2 (72 * C ^ 3)) 2 p := by
  obtain ⟨i,D,hi,hj,hT,hΩ,hu,hx,F,⟨G⟩⟩ := h
  exact ⟨i,D,outerTime,outerFactor,hi,hj,hT,hΩ,G.control hj.tgt hu hx⟩

theorem ArcEndpoint.near (h : N.ArcEndpoint σ b) :
    ∃ j η B, 0 < η ∧ ∀ᶠ s in 𝓝 b, ContinuousAt σ s ∧ σ s ∈ (N.base j).source ∧
      ContDiffAt ℝ 2 (N.base j ∘ σ) s ∧ ArcTest (N.data j) (N.base j ∘ σ) η B s := by
  obtain ⟨hc,j,hj,hy,ht⟩ := h
  have hi : ∀ᶠ s in 𝓝 b, σ s ∈ (N.base j).source :=
    hc.preimage_mem_nhds ((N.base j).open_source.mem_nhds hj)
  obtain ⟨η,B,hη,hB⟩ := ambient_test hy
    (N.regular _ _ ((N.base j).map_source hj)).toRegularAt ht
  refine ⟨j,η,B,hη,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hi,hy.eventually (by norm_num),hB]
    with s hs hd hb
  have hs' := hs.self_of_nhds
  refine ⟨?_,hs',hd,hb⟩
  apply (((N.base j).symm.continuousAt ((N.base j).map_source hs')).comp
    (f := N.base j ∘ σ) hd.continuousAt).congr
  exact hs.mono fun _ hu => (N.base j).left_inv hu

namespace IsometricImage
variable (H : A.IsometricImage N φ)
include H

theorem scalar (hc : ContinuousAt σ t) (hy : ContDiffAt ℝ 2 (N.base j ∘ σ) t)
    (hs : σ t ∈ φ.target) (hj : σ t ∈ (N.base j).source)
    (ht : ArcTest (N.data j) (N.base j ∘ σ) η B t)
    (hg : A.Controlled T Ω C M (φ.symm (σ t))) (hη : 0 < η)
    (hK : max C (max η⁻¹ (B * C)) ≤ K) :
    TimelikeScalarAt (T ∘ φ.symm ∘ σ) (deriv (T ∘ φ.symm ∘ σ)) (Ω ∘ φ.symm ∘ σ) K M t := by
  obtain ⟨i,D,S,R,hi,hf,hT,hΩ,hE⟩ := hg
  obtain ⟨hz,ha⟩ := H.arc hc hy hs hi hj ht
  obtain ⟨hd,hv⟩ := arc_derivs hz
  have hP := ((φ.symm.continuousAt hs).comp hc).tendsto
  exact hE.scalar hf hd hv ha hη hK (hP.eventually hT) (hP.eventually hΩ)

/-- **Local timelike obstruction.** The compactifying factor is uniformly
positive on an actual final parameter interval. No assumption about its
limit is used. -/
theorem barrier (he : N.ArcEndpoint σ b) (hs : ∀ᶠ s in 𝓝[<] b, σ s ∈ φ.target)
    (hg : ∀ᶠ s in 𝓝[<] b, A.Controlled T Ω C M (φ.symm (σ s))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[<] b, δ ≤ Ω (φ.symm (σ s)) := by
  obtain ⟨j,η,B,hη,hj⟩ := he.near
  let K := max 0 (max C (max η⁻¹ (B * C)))
  apply TimelikeScalarAt.tail (K := K) (T := T ∘ φ.symm ∘ σ)
    (w := deriv (T ∘ φ.symm ∘ σ)) (Ω := Ω ∘ φ.symm ∘ σ) (M := M) (le_max_left _ _)
  filter_upwards [hj.filter_mono nhdsWithin_le_nhds,hs,hg] with t ht hst hgt
  exact H.scalar ht.1 ht.2.2.1 hst ht.2.1 ht.2.2.2 hgt hη (le_max_right _ _)

/-- The direct outer obstruction, for the raw frame hypotheses on
the regular side and no condition on a limiting frame at infinity. -/
theorem outer_barrier (he : N.ArcEndpoint σ b) (hs : ∀ᶠ s in 𝓝[<] b, σ s ∈ φ.target)
    (hg : ∀ᶠ s in 𝓝[<] b, A.Outer T Ω C (φ.symm (σ s))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[<] b, δ ≤ Ω (φ.symm (σ s)) :=
  H.barrier he hs (hg.mono fun _ hu => hu.controlled)

end IsometricImage
end Vacuum.Global.Ambient
