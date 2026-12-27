module

public import Vacuum.Global.ExpInverse
public import Vacuum.Global.CrossingImage

/-!
# Comparison on a whole radial segment

The image in the complete spacetime is treated as a global geodesic
on the segment, then compared by phase uniqueness with an independently
constructed coordinate solution. No chart is required a priori to
contain the whole image.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open CoordinateData

variable {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {M : Ambient X I} {A : PhysicalAtlas Y P J} {i : I} {j : J} {F G : FanMap}
  {z w : Phase} {V : Set X} {f : X → Y}

theorem Ambient.draw (h : (M.data i).Radial F z) (ho : IsOpen V)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, (F (t,z)).1 ∈ (M.base i).target ∧
      (M.base i).symm (F (t,z)).1 ∈ V) :
    ∃ S γ, IsOpen S ∧ Icc (0:ℝ) 1 ⊆ S ∧ M.OpenGeodesic S γ ∧ MapsTo γ S V ∧
      (∀ t ∈ S, γ t = (M.base i).symm (F (t,z)).1 ∧
        γ t ∈ (M.base i).source ∧ M.phase i γ t = F (t,z)) := by
  let α (t : ℝ) := (F (t,z)).1
  let v (t : ℝ) := (F (t,z)).2
  let e := M.base i
  let S := {t : ℝ | t ∈ Ioo (-2:ℝ) 2 ∧ α t ∈ e.target ∧ e.symm (α t) ∈ V}
  have hd (t) (ht : t ∈ S) : HasDerivAt α (v t) t :=
    (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivAt _ (h.deriv _ ht.1)
  have hv (t) (ht : t ∈ S) : HasDerivAt v ((M.data i).acceleration (α t) (v t)) t :=
    (ContinuousLinearMap.snd ℝ R4 R4).hasFDerivAt.comp_hasDerivAt _ (h.deriv _ ht.1)
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hc := (hd _ ht).continuousAt
    exact inter_mem (isOpen_Ioo.mem_nhds ht.1) (inter_mem
      (hc.preimage_mem_nhds (e.open_target.mem_nhds ht.2.1))
      (((e.symm.continuousAt ht.2.1).comp hc).preimage_mem_nhds (ho.mem_nhds ht.2.2)))
  have he (t) (ht : t ∈ S) : α t ∈ e.target := ht.2.1
  refine ⟨S,e.symm ∘ α,hopen,?_,of_coordinates (i := i) hopen he hd hv,
    fun _ ht => ht.2.2,fun t ht => ⟨rfl,e.map_target (he t ht),?_⟩⟩
  · intro t ht
    exact ⟨Icc_subset_Ioo (by norm_num) (by norm_num) ht,hs _ ht⟩
  · exact lift_phase (N := M) (i := i) hopen he hd ht

namespace Ambient.LocalMapOn

theorem transfer [T2Space P] (h : M.LocalMapOn A.ambient f V) (ho : IsOpen V)
    (hα : (M.data i).Radial F z)
    (hβ : (A.data j).Radial G w)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, (F (t,z)).1 ∈ (M.base i).target ∧
      (M.base i).symm (F (t,z)).1 ∈ V)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, (G (t,w)).1 ∈ (A.base j).target)
    (hy : f ((M.base i).symm z.1) ∈ (A.base j).source)
    (hw : w = (A.base j (f ((M.base i).symm z.1)),
      fderiv ℝ (A.base j ∘ f ∘ (M.base i).symm) z.1 z.2)) :
    A.base j (f ((M.base i).symm (F (1,z)).1)) = (G (1,w)).1 ∧
      f ((M.base i).symm (F (1,z)).1) ∈ (A.base j).source := by
  obtain ⟨S,γ,hS,hsub,hgeo,hV,hph⟩ := draw hα ho hs
  have h₀ : (0:ℝ) ∈ S := hsub (by simp)
  have h₁ : (1:ℝ) ∈ S := hsub (by simp)
  have hgeo' := h.open_geodesic hgeo hS hV
  have hγ₀ := (hph 0 h₀).1
  rw [hα.initial] at hγ₀
  have hj : (f ∘ γ) 0 ∈ (A.base j).source := by simpa only [Function.comp_apply,hγ₀]
  have hph₀ := (hph 0 h₀).2.2.trans hα.initial
  have hpos : M.base i (γ 0) = z.1 := congrArg Prod.fst hph₀
  have hvel : deriv (M.base i ∘ γ) 0 = z.2 := congrArg Prod.snd hph₀
  have hβ₀ : A.ambient.phase j (f ∘ γ) 0 = w := by
    rw [hw]
    refine Prod.ext (congrArg (A.base j ∘ f) hγ₀) ?_
    exact ((h.velocity hgeo h₀ (hV h₀) (hph _ h₀).2.1 hj).deriv).trans
      (by rw [hpos,hvel]; rfl)
  let ψ := fun t => (A.bundle j).symm (G (t,w))
  have htarget (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : G (t,w) ∈ (A.bundle j).target := by
    rw [A.target]
    exact ⟨ht t h,mem_univ _⟩
  have hg : A.Geodesic (Icc 0 1) ψ := by
    apply A.geodesic_of_coordinates (i := j) (α := fun t => G (t,w))
    intro t ht
    exact ⟨htarget t ht,(hβ.deriv t (Icc_subset_Ioo (by norm_num) (by norm_num) ht)).hasDerivWithinAt⟩
  have he : A.state (f ∘ γ) 0 = ψ 0 := by
    rw [PhysicalAtlas.state_of_chart hgeo' h₀ hj,hβ₀]
    unfold ψ
    rw [hβ.initial]
  have he₁ := ((PhysicalAtlas.geodesic_state hgeo').restrict hsub).unique_on hg
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  have hx : A.π (ψ 1) = f ((M.base i).symm (F (1,z)).1) := by
    rw [← he₁,A.state_fst,Function.comp_apply,(hph _ h₁).1]
  have hm : ψ 1 ∈ (A.bundle j).source := (A.bundle j).map_target (htarget 1 (by simp))
  rw [← hx,← A.fst j _ hm]
  exact ⟨congrArg Prod.fst ((A.bundle j).right_inv (htarget 1 (by simp))),
    (A.source _ _).mp hm⟩

end Ambient.LocalMapOn
end Vacuum.Global
