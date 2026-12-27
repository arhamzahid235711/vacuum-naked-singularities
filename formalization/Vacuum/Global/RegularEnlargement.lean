module

public import Vacuum.Global.SweepAgreement

/-!
# A regular missing support contradicts maximality of the comparison

Inputs are actual vacuum metrics, the past set property, geometric
support and all-direction null completeness of the target. Neither a
spacelike restart assumption nor a no-boundary-pair condition is used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.PhysicalAtlas

variable {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [T2Space Y] [T2Space P] {M : Ambient X I} {A : PhysicalAtlas Y P J}
  {R : M.DiamondOrder} {U V : Set X} {f f₀ : X → Y} {r : X} {L : X → ℝ}

theorem NC.enlarge (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (h : M.Support V r L)
    (ho : IsOpen V) (hp : R.Past V) (hf : M.LocalMapOn A.ambient f V) :
    ∃ O : Set X, ∃ g : X → Y, IsOpen O ∧ r ∈ O ∧
      M.LocalMapOn A.ambient g O ∧ EqOn f g (V ∩ O) := by
  obtain ⟨i,j,H,hH⟩ := hNC.bridge hM hA h ho hf
  obtain ⟨Φ,hΦ,hj⟩ := hH.restart hM hA hm ((ambient_vacuum hA.one).mpr ha) hf
  obtain ⟨e,he,hi,hy⟩ := hΦ.map hj
  have hu := e.open_source.mem_nhds he
  have hv := h.2.1.agreement hA.one hp hf hi.localMap hu hy
  obtain ⟨O,hsub,hO,hr⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  exact ⟨O,e,hO,hr,fun x hx => hi.localMap x (hsub hx).1,fun _ hx => (hsub hx.2).2 hx.1⟩

theorem NC.total [T2Space X] (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (h : R.Largest A.ambient U f₀ V f)
    (hk : ∀ q, IsCompact (R.missing V q)) (hd : R.LocalDistances) : V = univ := by
  by_contra hn
  obtain ⟨r,L,hr,hs⟩ := hd.support hk hn
  obtain ⟨O,g,ho,h₀,hg,he⟩ := hNC.enlarge hM hA hm ha hs h.1.opened h.1.past h.1.localMap
  exact h.no_extension hk hr ho h₀ hg he

end Vacuum.Global.PhysicalAtlas
