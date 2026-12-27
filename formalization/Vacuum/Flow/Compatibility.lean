module

public import Vacuum.Flow.Metric
public import Vacuum.Geometry.Vertex

/-!
# Compatibility of the connection on the limiting crossing chart

Only convergence of the first jet is used. Curvature need not be
defined at the point under consideration.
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

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

structure Compatible (g : Vec → Bilinear) (x : Vec) (C : Coeff) : Prop where
  diff : DifferentiableAt ℝ g x
  symm : ∀ u v, g x u v = g x v u
  torsion : ∀ u v, C u v = C v u
  metric : ∀ w u v, fderiv ℝ g x w u v = g x (C w u) v + g x u (C w v)

variable {x : Vec} {C : Coeff}

theorem compatible (m : Lorentz) (hx : x ∈ m.domain) :
    Compatible m.g x (m.Γ x) :=
  ⟨(m.regular x hx).differentiableAt (by norm_num),m.g_symm hx,m.Γ_symm hx,m.compatibility hx⟩

theorem limit_gamma (h : MetricLimit M g l D₀) (hx : x ∈ D₀) (v w : Vec) :
    Tendsto (fun i => (M i).Γ x v w) l (𝓝 (christoffel (jet g x) v w)) := by
  let φ := fun p : Bilinear × Tri => christoffel p v w
  have hφ : ContinuousAt φ (jet g x) := christoffel_at (p := jet g x)
    (a := fun _ => v) (b := fun _ => w) (h.invertible hx) continuousAt_const continuousAt_const
  have hj := h.jets.tendsto_at hx
  change Tendsto (φ ∘ (fun i => jet (M i).g x)) l (𝓝 (φ (jet g x)))
  exact Tendsto.comp hφ hj

theorem compatible_limit [NeBot l] (h : MetricLimit M g l D₀) (hx : x ∈ D₀) :
    Compatible g x (christoffel (jet g x)) := by
  have hv : Tendsto (fun i => (M i).g x) l (𝓝 (g x)) := h.values.tendsto_at hx
  have hd : Tendsto (fun i => fderiv ℝ (M i).g x) l (𝓝 (fderiv ℝ g x)) := h.first.tendsto_at hx
  have hc := limit_gamma h hx
  have hh : ∀ᶠ i in l, x ∈ (M i).domain := h.inside.mono fun _ hi => hi hx
  refine ⟨(h.regular _ hx).differentiableAt (by simp),?_,?_,?_⟩
  · intro u v
    have he (z : Vec) : Tendsto (fun _ : ι => z) l (𝓝 z) := tendsto_const_nhds
    have hg (y z : Vec) := tendsto_apply (tendsto_apply hv (he y)) (he z)
    refine tendsto_nhds_unique_of_eventuallyEq (hg u v) (hg v u) ?_
    exact hh.mono fun i hi => (M i).g_symm hi u v
  · intro u v
    exact tendsto_nhds_unique_of_eventuallyEq (hc u v) (hc v u)
      (hh.mono fun i hi => (M i).Γ_symm hi u v)
  · intro w u v
    have he (z : Vec) : Tendsto (fun _ : ι => z) l (𝓝 z) := tendsto_const_nhds
    have hw : Tendsto (fun i => fderiv ℝ (M i).g x w) l (𝓝 (fderiv ℝ g x w)) :=
      tendsto_apply (V := Vec) (W := Bilinear) hd (he w)
    have hh' := tendsto_apply (tendsto_apply hw (he u)) (he v)
    have hj := tendsto_apply (tendsto_apply hv (hc w u)) (he v)
    have hk := tendsto_apply (tendsto_apply hv (he u)) (hc w v)
    refine tendsto_nhds_unique_of_eventuallyEq hh' (hj.add hk) ?_
    exact hh.mono fun i hi => (M i).compatibility hi w u v

end Vacuum.Flow.Optical
