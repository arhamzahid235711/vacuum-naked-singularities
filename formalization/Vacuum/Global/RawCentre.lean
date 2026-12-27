module

public import Vacuum.Global.Dilations
public import Vacuum.Global.ReferenceMaximal

/-!
# Raw homogeneous input for the centre obstruction

Derive the radial orientation, kinematic and connection bounds
and the causal links on the centre tail in the actual chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
open Geometry

local instance : NormedAddCommGroup (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := R4) (F := Bilinear4)
local instance : NormedSpace ℝ (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := R4) (F := Bilinear4)

variable {X I Y J B B' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace B']
  (A : Ambient X I)

/-- Homogeneous chart rule on the region and the first-jet bounds
only on the designated centre ray. The direction of physical future
is the one with decreasing positive radius. -/
structure RawCentre (U : Set X) (H : ℝ → X → X) (o : X) (p : ℝ → X) : Prop where
  openSet : IsOpen U
  joined : IsPreconnected U
  anchor : o ∈ U
  maps : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∃ i, A.DilatesAt (H t) t i x
  ray : ∃ i, ‖A.base i o - timeAxis‖ ≤ 1/16 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), H t o = p t ∧ A.DilatesAt (H t) t i o ∧
      ‖(A.data i).g (t • A.base i o) - minkowski‖ ≤ 1/8 ∧
      t * ‖fderiv ℝ (A.data i).g (t • A.base i o)‖ ≤ 1/768 ∧
      (A.data i).g (t • A.base i o) ((A.data i).T (t • A.base i o)) (-timeAxis) < 0

variable {A} {N : Ambient Y J} {U : Set X} {H : ℝ → X → X} {o : X}
  {p : ℝ → X} {i : I} {φ : OpenPartialHomeomorph X Y}
  {a : X → B} {b : Y → B'} {t₀ : ℝ} {T Ω : X → ℝ}

theorem RawCentre.geometric (D : A.RawCentre U H o p) : A.CentreScaling U H o p := by
  refine ⟨⟨D.openSet,D.joined,?_⟩,D.anchor,?_⟩
  · filter_upwards [scale_pos,D.maps] with t ht hm
    intro x hx
    obtain ⟨i,hi⟩ := hm x hx
    exact hi.scale ht
  obtain ⟨i,hr,hp⟩ := D.ray
  obtain ⟨s,hs⟩ := hp.exists
  refine ⟨i,A.base i o,1/16,by norm_num,hs.2.1.src,?_⟩
  filter_upwards [scale_pos,hp] with t ht h
  obtain ⟨he,hf,hg,hd,h₀⟩ := h
  obtain ⟨h₁,h₂⟩ := hf.rule.self_of_nhds
  have hlevi := A.regular i _ ((A.base i).map_source h₁)
  rw [h₂] at hlevi
  exact ⟨he,he ▸ h₁,he ▸ h₂,axisAt_of_metric ht hlevi hr hg hd h₀,
    IsometryJet.dilation_derivative hf.coordinates⟩

theorem chart_causal {z : ℝ → R4} {s : ℝ} {v : R4}
    (hz : z s ∈ (A.base i).target) (hC : ContDiffAt ℝ 1 z s) (hd : HasDerivAt z v s)
    (hv : (A.data i).null (z s) v ∨ (A.data i).timelike (z s) v) :
    A.CausalAt ((A.base i).symm ∘ z) s := by
  have he : A.base i ∘ (A.base i).symm ∘ z =ᶠ[𝓝 s] z := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds ((A.base i).open_target.mem_nhds hz)]
      with r hr
    exact (A.base i).right_inv hr
  exact ⟨((A.base i).symm.continuousAt hz).comp hd.continuousAt,
    i,v,(A.base i).map_target hz,hC.congr_of_eventuallyEq he,
    hd.congr_of_eventuallyEq he,by simpa only [Function.comp_apply,(A.base i).right_inv hz] using hv⟩

theorem CentreScaling.centre (C : A.CentreScaling U H o p) : ∃ τ, A.Centre p τ := by
  obtain ⟨i,r,ρ,hρ,_,h⟩ := C.radial
  obtain ⟨τ,hτ,he⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp h
  refine ⟨τ,hτ,?_⟩
  intro s t hs hst ht
  let z := fun u : ℝ => (-u) • r
  let γ := (A.base i).symm ∘ z
  have hpoint (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) τ) : γ (-u) = p u := by
    obtain ⟨-,hi,hz,-⟩ := he hu
    simp only [γ,z,Function.comp_apply,neg_neg,← hz,(A.base i).left_inv hi]
  rw [← hpoint t ⟨hs.trans_le hst,ht⟩,← hpoint s ⟨hs,hst.trans ht⟩]
  apply Link.segment (neg_le_neg hst)
  intro u hu
  have hv : -u ∈ Ioc (0 : ℝ) τ := ⟨by linarith only [hu.2,hs],by linarith only [hu.1,ht]⟩
  obtain ⟨-,hi,hz,ha,-⟩ := he hv
  have hd : HasDerivAt z (-r) u := by simpa only [z,Pi.neg_apply,neg_smul,one_smul] using
    ((hasDerivAt_id' u).neg.smul_const r)
  refine chart_causal (i := i) ?_ (contDiffAt_id.neg.smul contDiffAt_const) hd
    (Or.inr ?_)
  · change (-u) • r ∈ (A.base i).target
    rw [← hz]
    exact (A.base i).map_source hi
  simpa only [z,add_zero] using ha.cone 0 (by simpa using hρ.le)

theorem RawCentre.maximal [T2Space Y] [SecondCountableTopology Y] [T2Space B']
    (D : A.RawCentre U H o p) (S : A.ScaledRegions a p t₀ T Ω) (h : A.Nonflat U)
    (E : A.IsometricImage N φ) (F : AttachedMap a b φ) (R : N.DiamondOrder)
    {mark : Set B'} (hpast : N.PastEndpoints b mark) (hcollar : Collared b mark φ.target) :
    Function.Surjective φ :=
  S.maximal D.geometric h E F R hpast hcollar

end Vacuum.Global.Ambient
