module

public import Vacuum.Global.AmbientGeodesic
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Lifting open geodesics and recovering the initial phase

The chart derivative of an ambient curve defines a single physical
bundle state. A finite right-hand velocity limit gives the corresponding
one-sided position derivative. This permits recovery of a normalized
collar solution from a phase limit, without prescribing a collar ODE as
part of the open-geodesic definition.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem entrance_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f v : ℝ → E} {u : E}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (hv : Tendsto v (𝓝[>] 0) (𝓝 u))
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt f (v t) t) :
    HasDerivWithinAt f u (Ici 0) 0 := by
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis_Ioc 0).eventually_iff.mp hd
  have hG := Ioc_mem_nhdsGT hb
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun _ ht => (hb' ht).differentiableAt.differentiableWithinAt)
    (hf.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)) hG
    (hv.congr' (hd.mono fun _ ht => ht.deriv.symm))

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

def state (f : ℝ → X) (t : ℝ) : P :=
  let i := Classical.choose (A.cover (f t))
  (A.bundle i).symm (A.ambient.phase i f t)

variable {A} {f : ℝ → X} {S : Set ℝ} {i : I} {t : ℝ}

theorem phase_target (hi : f t ∈ (A.base i).source) :
    A.ambient.phase i f t ∈ (A.bundle i).target := by
  rw [A.target]
  exact ⟨(A.base i).map_source hi,mem_univ _⟩

theorem state_fst (A : PhysicalAtlas X P I) (f : ℝ → X) (t : ℝ) :
    A.π (A.state f t) = f t := by
  let i := Classical.choose (A.cover (f t))
  have hi : f t ∈ (A.base i).source := Classical.choose_spec (A.cover (f t))
  have his : A.state f t ∈ (A.bundle i).source := (A.bundle i).map_target (phase_target hi)
  have he : A.bundle i (A.state f t) = A.ambient.phase i f t :=
    (A.bundle i).right_inv (phase_target hi)
  apply (A.base i).injOn ((A.source _ _).mp his) hi
  rw [← A.fst _ _ his,he]
  rfl

theorem state_source (hi : f t ∈ (A.base i).source) :
    A.state f t ∈ (A.bundle i).source :=
  (A.source i _).mpr (by rw [A.state_fst]; exact hi)

/-- The lifted phase is independent of the chart used in its definition. -/
theorem state_phase (h : A.ambient.OpenGeodesic S f) (ht : t ∈ S)
    (hi : f t ∈ (A.base i).source) :
    A.bundle i (A.state f t) = A.ambient.phase i f t := by
  let j := Classical.choose (A.cover (f t))
  have hj : f t ∈ (A.base j).source := Classical.choose_spec (A.cover (f t))
  have he : A.bundle j (A.state f t) = A.ambient.phase j f t :=
    (A.bundle j).right_inv (phase_target hj)
  refine Prod.ext ?_ ?_
  · rw [A.fst _ _ (state_source hi),A.state_fst]; rfl
  rw [A.velocity _ _ _ (state_source hj) (state_source hi),he,A.state_fst]
  have hd := (A.change j i _ hj hi).deriv.comp_hasDerivAt
    (f := A.base j ∘ f) t (h.diff j _ ht hj).hasDerivAt
  have hg : HasDerivAt (A.base i ∘ f) (fderiv ℝ (A.base i ∘ (A.base j).symm)
      (A.base j (f t)) (deriv (A.base j ∘ f) t)) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [(h.cont t ht).preimage_mem_nhds ((A.base j).open_source.mem_nhds hj)]
      with u hu
    simp only [Function.comp_apply,(A.base j).left_inv hu]
  exact hg.deriv.symm

theorem state_of_chart (h : A.ambient.OpenGeodesic S f) (ht : t ∈ S)
    (hi : f t ∈ (A.base i).source) :
    A.state f t = (A.bundle i).symm (A.ambient.phase i f t) := by
  rw [← state_phase h ht hi,(A.bundle i).left_inv (state_source hi)]

theorem geodesic_state (h : A.ambient.OpenGeodesic S f) : A.Geodesic S (A.state f) := by
  apply Geodesic.of_local
  intro t ht
  obtain ⟨i,hi⟩ := A.cover (f t)
  let W := S ∩ f ⁻¹' (A.base i).source
  have hw : W ∈ 𝓝[S] t := inter_mem_nhdsWithin _ ((h.cont _ ht).preimage_mem_nhds
    ((A.base i).open_source.mem_nhds hi))
  have hg : A.Geodesic W ((A.bundle i).symm ∘ A.ambient.phase i f) := by
    apply A.geodesic_of_coordinates
    intro u hu
    exact ⟨phase_target hu.2,(h.phase_deriv hu.1 hu.2).hasDerivWithinAt⟩
  exact ⟨W,⟨ht,hi⟩,hw,hg.congr (fun _ hu => state_of_chart h hu.1 hu.2)⟩

end PhysicalAtlas
end Vacuum.Global
