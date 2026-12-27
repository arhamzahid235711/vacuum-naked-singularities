module

public import Vacuum.Flow.Chart

/-!
# Passage of the geometrical affine cut across a rough hypersurface

The inputs on the metric are tangential convergence of its first
jet and control of the pure transverse second derivative. The
geodesic families of the approximants and the normality of their
transported angular fields are conclusions.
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

open Band (cylinder Patch TwoJets)
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [NeBot l]

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

theorem crossing_band (h : MetricLimit M g l D₀)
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
    (hL : IsCompact L) (hl : Convex ℝ L) (hx : cylinder L ⊆ interior (strip a b K))
    (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hd : ∀ z ∈ cylinder L, (induced e b₀ (g ∘ chart e u₀ δ) Z z).PosDef)
    (hs₀ : ∀ z ∈ cylinder L, 0 < clock Z z)
    {α β : ℝ} (hα : α < β)
    (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2)
    (hf : ∀ x ∈ L, (Z r x).1.2 ∈ Ioo α β) :
    ∃ A, Crossing (n+3) l a b K R e u₀ δ
      (fun i t x => (M i).Γ (chart e u₀ δ (t,x)))
      (post christoffel (sampled e u₀ δ g)) P p A Z ∧
    ∃ C D, TwoJets l L C D σ (fun i => shift α β r (A i)) (shift α β r Z)
      (fun i => physical (M i).g e u₀ δ α β b₀ (A i)) (physical g e u₀ δ α β b₀ Z) := by
  have hab : a ≤ b := (hi (left_mem_Icc.mpr zero_le_one)).1.trans
    (hi (left_mem_Icc.mpr zero_le_one)).2
  have hr' := Ioo_subset_Icc_self hr
  obtain ⟨A,hA⟩ := metric_crossing h hδ hab hc hm hj hK hR hs hw hp h0 hz hin
  obtain ⟨T,hT,ht₁,ht₂⟩ := exists_compact_between (isCompact_Icc.prod hL) isOpen_interior hx
  have hB := chart_patch h hc hm hj hv hi hr' hsig hsu ht
  refine ⟨A,hA,hA.geometric hab hR hs hK hw (coefficients h hc hm hj) hp hT ht₂ hL hl
    ht₁ hr' hsig hsu hb hB hd hs₀ hα he hf ?_ ?_ hn hN⟩
  · exact fun _ hw => compatible_limit h (hm hw)
  · exact h.inside.mono fun i hi _ hw => compatible (M i) (hi (hm hw))

end Vacuum.Flow.Optical
