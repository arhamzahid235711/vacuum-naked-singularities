module

public import Vacuum.Flow.Transverse

/-!
# Tangential derivatives of the actual metric in rescaled optical time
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

def linearPart (e : (ℝ × Y) ≃L[ℝ] Vec) (δ : ℝ) : (ℝ × Y) →L[ℝ] Vec :=
  e.toContinuousLinearMap.comp (((-δ) • ContinuousLinearMap.fst ℝ ℝ Y).prod
    (ContinuousLinearMap.snd ℝ ℝ Y))

theorem chart_derivative (z : ℝ × Y) :
    HasFDerivAt (chart e u₀ δ) (linearPart e δ) z := by
  have ht : chart e u₀ δ = fun y => e (u₀,0) + linearPart e δ y := by
    funext y
    change e (u₀ - δ*y.1,y.2) = e (u₀,0) + e ((-δ) * y.1,y.2)
    rw [← map_add]
    simp [sub_eq_add_neg]
  rw [ht]
  exact (linearPart e δ).hasFDerivAt.const_add _

def pullGradient (e : (ℝ × Y) ≃L[ℝ] Vec) (δ : ℝ) (p : Bilinear × Tri) :=
  p.2.comp (linearPart e δ)

theorem gradient_formula (h : ∀ z ∈ strip a b S, ContDiffAt ℝ 1 g (chart e u₀ δ z)) :
    Agree a b S (post (pullGradient e δ) (sampled e u₀ δ g))
      (tangentialJet (g ∘ chart e u₀ δ)) := by
  intro t ht y hy
  have hc : ContinuousAt (fun x => chart e u₀ δ (t,x)) y :=
    (chart_derivative (e := e) (u₀ := u₀) (δ := δ) (t,y)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  filter_upwards [hc.eventually ((h (t,y) ⟨ht,hy⟩).eventually (by simp))] with x hx
  exact (fderiv_comp _ (hx.differentiableAt (by simp))
    (chart_derivative (t,x)).differentiableAt).trans
      (by rw [(chart_derivative (t,x)).fderiv]; rfl) |>.symm


local instance : NormedAddCommGroup ((ℝ × Y) →L[ℝ] Bilinear) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := ℝ × Y) (F := Bilinear)
local instance : NormedSpace ℝ ((ℝ × Y) →L[ℝ] Bilinear) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := ℝ × Y) (F := Bilinear)

theorem gradient_jets [FiniteDimensional ℝ Y] (h : MetricLimit M g l D₀)
    (hc : IsCompact S) (hm : MapsTo (chart e u₀ δ) (strip a b S) D₀)
    (hj : Jets l a b S (n+1) (fun i => sampled e u₀ δ (M i).g) (sampled e u₀ δ g)) :
    Jets l a b S (n+1) (fun i => tangentialJet ((M i).g ∘ chart e u₀ δ))
      (tangentialJet (g ∘ chart e u₀ δ)) := by
  have hu : ContDiff ℝ (↑(n+1 : ℕ)) (pullGradient e δ) :=
    ContDiff.clm_comp (𝕜 := ℝ) (E := ℝ × Y) (F := Vec) (G := Bilinear) (X := Bilinear × Tri)
      (g := fun p : Bilinear × Tri => p.2)
      (f := fun _ => linearPart e δ) contDiff_snd contDiff_const
  have hh := hj.smooth (φ := pullGradient e δ) hc (fun _ _ => hu.contDiffAt)
  refine hh.congr (gradient_formula fun _ hz => h.regular _ (hm hz)) ?_
  filter_upwards [h.inside] with i hi
  exact gradient_formula fun _ hz => ((M i).regular _ (hi (hm hz))).of_le (by norm_num)

theorem chart_patch [FiniteDimensional ℝ Y] [NeBot l] (h : MetricLimit M g l D₀)
    (hc : IsCompact S) (hm : MapsTo (chart e u₀ δ) (strip a b S) D₀)
    (hj : Jets l a b S (n+1) (fun i => sampled e u₀ δ (M i).g) (sampled e u₀ δ g))
    (hv : Convex ℝ S) (hi : Icc (0:ℝ) 1 ⊆ Icc a b)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : 0 < σ) (hs : σ ≤ 1) {C : ℝ}
    (ht : NormalControl l S C σ r (fun i => (M i).g ∘ chart e u₀ δ) (g ∘ chart e u₀ δ)) :
    Band.Patch l S 0 σ (fun _ _ => r) (fun _ => r)
      (fun i => (M i).g ∘ chart e u₀ δ) (g ∘ chart e u₀ δ) := by
  have hh : MapsTo (chart e u₀ δ) (Band.cylinder S) D₀ := fun _ hz => hm ⟨hi hz.1,hz.2⟩
  have hu : ContDiff ℝ 2 (chart e u₀ δ) := by unfold chart; fun_prop
  refine ht.patch hc hv hr hp hs (fun z hz => (h.regular _ (hh hz)).comp z
    (hu.contDiffAt.of_le (by norm_num))) ?_ ((h.values.comp _).mono hh)
    hi (gradient_jets h hc hm hj)
  filter_upwards [h.inside] with i h' z hz
  exact ((M i).regular _ (h' (hh hz))).comp z hu.contDiffAt

end Vacuum.Flow.Optical
