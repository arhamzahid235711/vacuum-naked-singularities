module

public import Vacuum.Flow.Coefficients

/-!
# Crossing for Lorentz metrics in the common chart

All derivatives of the first metric jet beyond its value are taken
in the three variables transverse to the optical *coordinate line*,
hence tangent to the rough hypersurface. There is no estimate of a
normal derivative of the Christoffel symbols in this statement.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Flow.Optical
open Geometry Geometry.Lorentz

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

variable {ι : Type*} {l : Filter ι} {Y X : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {a b u₀ δ : ℝ} {S : Set Y} {n : ℕ} {e : (ℝ × Y) ≃L[ℝ] Vec}
    {M : ι → Lorentz} {g : Vec → Bilinear} {D : Set Vec}
    {K : Set X} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
    {p : X → Phase Y} {P : ι → X → Phase Y}

theorem metric_crossing (h : MetricLimit M g l D) (hd : 0 < δ) (hab : a ≤ b)
    (hc : IsCompact S) (hm : MapsTo (chart e u₀ δ) (strip a b S) D)
    (hj : Jets l a b S (n+1) (fun i => sampled e u₀ δ (M i).g) (sampled e u₀ δ g))
    (hK : IsCompact K) (hR : IsCompact R) (hs : Convex ℝ R) (hw : MapsTo project R S)
    (hp : Data l K n P p) (h0 : ∀ x ∈ K, 0 < (p x).2.2)
    (hz : Bunch a b K R (equation e δ (post christoffel (sampled e u₀ δ g))) p Z)
    (hin : MapsTo (Function.uncurry Z) (strip a b K) (interior R)) :
    ∃ A, Crossing n l a b K R e u₀ δ
      (fun i t x => (M i).Γ (chart e u₀ δ (t,x)))
      (post christoffel (sampled e u₀ δ g)) P p A Z :=
  crossing u₀ hd hab hK hR hs hw (coefficients h hc hm hj) hp hz h0 hin

end Vacuum.Flow.Optical
