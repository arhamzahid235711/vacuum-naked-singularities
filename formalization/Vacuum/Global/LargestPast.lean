module

public import Vacuum.Global.MissingPast

/-!
# The largest one-sided local comparison

Maps are defined on open past sets containing a prescribed collar.
Uniqueness on the overlap follows along actual causal chains from
the collar using the first-jet ODE. The union is a local isometry.
No injectivity in the target or maximal extension is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I Y J B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    {M : Ambient X I} (R : M.DiamondOrder) (N : Ambient Y J)

def Past (V : Set X) := ∀ x y, y ∈ V → R.rel x y → x ∈ V

structure Region (U : Set X) (f₀ : X → Y) (V : Set X) (f : X → Y) : Prop where
  opened : IsOpen V
  past : R.Past V
  contains : U ⊆ V
  agrees : EqOn f f₀ U
  localMap : M.LocalMapOn N f V

def Largest (U : Set X) (f₀ : X → Y) (V : Set X) (f : X → Y) : Prop :=
  R.Region N U f₀ V f ∧ ∀ W g, R.Region N U f₀ W g → W ⊆ V

variable {R N} {a : X → B} {m : Set B} {U V W : Set X} {f₀ f g : X → Y}
    [T2Space X] [SecondCountableTopology X] [T2Space Y]

theorem Region.compatible (hf : R.Region N U f₀ V f) (hg : R.Region N U f₀ W g)
    (hD : N.SymbolsC1) (hp : M.PastEndpoints a m) (hu : IsOpen U) (hc : Collared a m U) :
    EqOn f g (V ∩ W) := by
  let A := {x | x ∈ V ∩ W → f =ᶠ[𝓝 x] g}
  have hc' : Collared a m A := hc.mono (by
    intro x hx _
    exact (hu.eventually_mem hx).mono fun _ hy => (hf.agrees hy).trans (hg.agrees hy).symm)
  have ha : A = univ := by
    apply M.reaches_image hp hc'
    intro σ hσ h₀ h₁
    have hs : σ '' Icc (-1:ℝ) 0 ⊆ V ∩ W := by
      rintro _ ⟨t,ht,rfl⟩
      have h := R.contains (hσ.link ht.1 ht.2 le_rfl)
      exact ⟨hf.past _ _ h₁.1 h,hg.past _ _ h₁.2 h⟩
    have hstart := mem_image_of_mem σ (left_mem_Icc.mpr (show (-1:ℝ) ≤ 0 by norm_num))
    exact hf.localMap.germ_along hD hg.localMap (isPreconnected_Icc.image _ hσ.cont)
      hs hstart (mem_image_of_mem _ (right_mem_Icc.mpr (by norm_num))) (h₀ (hs hstart))
  intro x hx
  have h : x ∈ A := by rw [ha]; exact mem_univ _
  exact (h hx).self_of_nhds

theorem largest (hD : N.SymbolsC1) (hp : M.PastEndpoints a m) (hc : Collared a m U)
    (hU : IsOpen U) (hP : R.Past U) (h₀ : M.LocalMapOn N f₀ U) :
    ∃ V f, R.Largest N U f₀ V f := by
  classical
  let V := {x | ∃ W g, R.Region N U f₀ W g ∧ x ∈ W}
  have hall (x : X) : ∃ g : X → Y,
      x ∈ V → ∃ W, R.Region N U f₀ W g ∧ x ∈ W := by
    by_cases hx : x ∈ V
    · obtain ⟨W,g,hw,hxw⟩ := hx
      exact ⟨g,fun _ => ⟨W,hw,hxw⟩⟩
    exact ⟨f₀,fun h => (hx h).elim⟩
  choose G hG using hall
  let f (x : X) := G x x
  have hv {W : Set X} {g : X → Y} (hw : R.Region N U f₀ W g) : W ⊆ V :=
    fun x hx => ⟨W,g,hw,hx⟩
  have he {W : Set X} {g : X → Y} (hw : R.Region N U f₀ W g) : EqOn f g W := by
    intro x hx
    obtain ⟨Z,hz,hxz⟩ := hG x (hv hw hx)
    exact hz.compatible hw hD hp hU hc (show x ∈ Z ∩ W from ⟨hxz,hx⟩)
  have hu : R.Region N U f₀ U f₀ := ⟨hU,hP,Subset.rfl,fun _ _ => rfl,h₀⟩
  refine ⟨V,f,⟨?_,?_,hv hu,he hu,?_⟩,fun _ _ h => hv h⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨W,g,hw,hx⟩
    exact mem_of_superset (hw.opened.mem_nhds hx) (hv hw)
  · rintro x y ⟨W,g,hw,hy⟩ hxy
    exact hv hw (hw.past _ _ hy hxy)
  rintro x ⟨W,g,hw,hx⟩
  exact hw.localMap.congr hw.opened Subset.rfl (he hw).symm x hx

end Vacuum.Global.Ambient.DiamondOrder
