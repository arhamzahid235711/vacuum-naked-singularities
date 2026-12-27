module

public import Vacuum.Splice.Crossing
public import Vacuum.Vertex.Cover

/-!
# The compactified marked profile with regular endpoints

The order of quantification separates solving the normal flow from
identifying its geometric realizations. At the two ends the hypotheses
are on spacetime parametrizations, finite cuts and a shear-free tail.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

open Geometry Geometry.Lorentz


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {e : (ℝ × Y) ≃L[ℝ] Vec} {δ a b u₀ t r σ : ℝ} {Γ : ℝ → Y → Symbol Vec}
variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol Vec} {n : ℕ}
  {L : Set X} {T : Set (ℝ × X)} {b₀ : X → Fin 2 → X}
  {g : Vec → Bilinear} {M : ι → Lorentz} {D₀ : Set Vec}

open Splice
open Band (cylinder Patch TwoJets Profile)
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

variable {α β : ℝ} {U : ℝ × X → Vec} {f : ℝ × X → Profile}
    {F : ι → ℝ × X → Profile}

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [NeBot l]

theorem cone_profiles (h : MetricLimit M g l D₀)
    (hc : IsCompact S) (hm : MapsTo (chart e u₀ δ) (strip a b S) D₀)
    (hj : Jets l a b S (n+3+1) (fun i => sampled e u₀ δ (M i).g) (sampled e u₀ δ g))
    (hδ : 0 < δ) (hi : Icc (0:ℝ) 1 ⊆ Icc a b) (hv : Convex ℝ S)
    {C : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hsig : 0 < σ) (hsu : σ ≤ 1)
    (ht : NormalControl l S C σ r (fun i => (M i).g ∘ chart e u₀ δ) (g ∘ chart e u₀ δ))
    (hK : IsCompact K) (hR : IsCompact R) (hs : Convex ℝ R) (hw : MapsTo project R S)
    (hp : Data l K (n+3) P p) (h0 : ∀ x ∈ K, 0 < (p x).2.2)
    (hn : Initial g e u₀ δ a K p)
    (hN : ∀ᶠ i in l, Initial (M i).g e u₀ δ a K (P i))
    (hz : Bunch a b K R (equation e δ (post christoffel (sampled e u₀ δ g))) p Z)
    (hin : MapsTo (Function.uncurry Z) (strip a b K) (interior R))
    (hL : IsCompact L) (hK₀ : L ⊆ closure (interior L))
    (hl : Convex ℝ L) (hx : cylinder L ⊆ interior (strip a b K))
    (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hd : ∀ z ∈ cylinder L, (induced e b₀ (g ∘ chart e u₀ δ) Z z).PosDef)
    (hs₀ : ∀ z ∈ cylinder L, 0 < clock Z z)
    {α β : ℝ} (hα : α < β)
    (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2)
    (hf : ∀ x ∈ L, (Z r x).1.2 ∈ Ioo α β) (ha : 0 < α) :
    ∃ A, Crossing (n+3) l a b K R e u₀ δ
      (fun i t x => (M i).Γ (chart e u₀ δ (t,x)))
      (post christoffel (sampled e u₀ δ g)) P p A Z ∧
    ∀ (f : ℝ × X → Profile) (F : ι → ℝ × X → Profile),
      Represents L α β g b₀ (param e u₀ δ α β Z) f →
      (∀ᶠ i in l, Represents L α β (M i).g b₀ (param e u₀ δ α β (A i)) (F i)) →
      Ends l L α β b₀ F f →
      (∀ i, Band.SmoothSection L (F i)) →
      ∃ B D, Band.Profiles l L B D σ (fun i => front r (A i)) (front r Z) F f := by
  obtain ⟨A,hA,hq⟩ := global_profiles h hc hm hj hδ hi hv hr hsig hsu ht hK hR hs hw
    hp h0 hn hN hz hin hL hl hx hb hd hs₀ hα he hf ha
  refine ⟨A,hA,?_⟩
  intro f F hg hG ends hN
  exact hq f F hg hG (ends.data hL hK₀ hb hα) ends.ref.norm hN

end Vacuum.Flow.Optical
