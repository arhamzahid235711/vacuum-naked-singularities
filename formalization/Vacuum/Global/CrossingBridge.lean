module

public import Vacuum.Global.AlignedRay

/-!
# A C³ continuation on the known past side of a support disk

A single application of null completeness at an interior event and
the two small radial families give a smooth representative across the
disk. Its metric agreement is only claimed on the known, strict side.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open CoordinateData

variable {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {M : Ambient X I} {A : PhysicalAtlas Y P J} {i : I} {j : J}
  {L : X → ℝ} {V : Set X} {f : X → Y} {r : X}

namespace Ambient

structure PastBridge (M : Ambient X I) (i : I) (N : Ambient Y J) (j : J)
    (V : Set X) (f : X → Y) (r : X) (L : X → ℝ) (H : R4 → R4) : Prop where
  src : r ∈ (M.base i).source
  tgt : H (M.base i r) ∈ (N.base j).target
  smooth : ContDiffAt ℝ 3 H (M.base i r)
  level : ContDiffAt ℝ 3 (L ∘ (M.base i).symm) (M.base i r)
  normal : ∃ w, (M.data i).timelike (M.base i r) w ∧ ∀ v,
    fderiv ℝ (L ∘ (M.base i).symm) (M.base i r) v = (M.data i).g (M.base i r) w v
  equal : ∀ᶠ x in 𝓝 (M.base i r), L r < L ((M.base i).symm x) →
    x ∈ M.repr i V ∧ f ((M.base i).symm x) ∈ (N.base j).source ∧
      N.base j (f ((M.base i).symm x)) = H x

theorem Support.side {i : I} (h : M.Support V r L) (hi : r ∈ (M.base i).source) :
    ∀ᶠ x in 𝓝 (M.base i r), L r < L ((M.base i).symm x) → x ∈ M.repr i V := by
  have ht := (M.base i).map_source hi
  have he : Tendsto (M.base i).symm (𝓝 (M.base i r)) (𝓝 r) := by
    simpa only [(M.base i).left_inv hi] using ((M.base i).symm.continuousAt ht).tendsto
  filter_upwards [(M.base i).open_target.mem_nhds ht,he.eventually h.2.2] with x hx hv hl
  exact ⟨hx,hv hl⟩

end Ambient

namespace PhysicalAtlas

theorem NC.bridge [T2Space P] (hNC : A.NC)
    (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (h : M.Support V r L) (ho : IsOpen V) (H : M.LocalMapOn A.ambient f V) :
    ∃ i j K, M.PastBridge i A.ambient j V f r L K := by
  obtain ⟨γ,a,b,ψ,c,hγ,hv,hc,hψ,he⟩ := hNC.crossing hM.one h H
  obtain ⟨i,hi,hL,hn⟩ := h.2.1
  obtain ⟨j,hj⟩ := A.cover (ψ 0)
  have hi' : γ 0 ∈ (M.base i).source := by rw [hγ.center]; exact hi
  let α := M.phase i γ
  let β := A.ambient.phase j ψ
  let e := M.base i
  let F := A.base j
  have h₀ : (α 0).1 = M.base i r := congrArg e hγ.center
  have h₁ : (L ∘ e.symm) (α 0).1 = L r := by rw [h₀,Function.comp_apply,e.left_inv hi]
  have hL' : ContDiffAt ℝ 3 (L ∘ e.symm) (α 0).1 := by rw [h₀]; exact hL
  have hside : ∀ᶠ x in 𝓝 (α 0).1, (L ∘ e.symm) (α 0).1 < (L ∘ e.symm) x →
      x ∈ M.repr i V := by rw [h₁,h₀]; exact h.side hi
  obtain ⟨G⟩ := fan_exists (hM i (α 0).1 (e.map_source hi'))
  obtain ⟨K⟩ := fan_exists (hA j (β 0).1 (F.map_source hj))
  have hd := hγ.geodesic.phase_near (Ioo_mem_nhds hγ.left hγ.right) hi'
  have hd' := hψ.phase_near (i := j) (Ioi_mem_nhds hc.2) hj
  have hs := G.past (α := α) hd hL' (hγ.negative hi' hL') hside
  have ht := K.target (β := β) hd' (F.open_target.mem_nhds (F.map_source hj))
  have hal := H.aligned hγ hv hc hψ he hi' hj
  obtain ⟨s,hs,ht,ha⟩ := (hs.and ((ht.filter_mono nhdsWithin_le_nhds).and hal)).exists
  obtain ⟨B,hB,hB₀,hB'⟩ := H.bridge ho hs ht ha
  rw [h₁,h₀] at hB'
  rw [h₀] at hB hB₀
  refine ⟨i,j,B,hi,?_,hB,hL,hn,?_⟩
  · rw [hB₀]; exact F.map_source hj
  filter_upwards [h.side hi,hB'] with x hx hb hl
  exact ⟨hx hl,(hb hl).2,(hb hl).1⟩

end PhysicalAtlas
end Vacuum.Global
