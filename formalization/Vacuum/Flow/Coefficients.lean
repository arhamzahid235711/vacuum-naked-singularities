module

public import Vacuum.Flow.LocalMap
public import Vacuum.Flow.Crossing
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The coordinate equation for the Levi-Civita connection

The full first metric jet is taken in spacetime. All further state
derivatives in this result hold the rough coordinate fixed. The
reference is allowed to lose a second normal derivative.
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

theorem smooth_symbols {p : Bilinear × Tri}
    (hp : ∃ e : Vec ≃L[ℝ] Covec, p.1 = e.toContinuousLinearMap) (n : ℕ) :
    ContDiffAt ℝ n christoffel p := by
  have hi : ContDiffAt ℝ n (fun p : Bilinear × Tri => p.1.inverse) p := by
    refine ContDiffAt.comp (g := ContinuousLinearMap.inverse) (f := Prod.fst)
      (x := p) ?_ contDiffAt_fst
    obtain ⟨e,he⟩ := hp
    rw [he]
    exact contDiffAt_map_inverse e
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  have ht : ContDiffAt ℝ n (fun p : Bilinear × Tri => p.2) p := contDiffAt_snd
  have hv : ContDiffAt ℝ n (fun _ : Bilinear × Tri => v) p := contDiffAt_const
  have hw : ContDiffAt ℝ n (fun _ : Bilinear × Tri => w) p := contDiffAt_const
  have hs : ContDiffAt ℝ n (fun q : Bilinear × Tri => swapFirst q.2) p :=
    swapFirst.contDiff.contDiffAt.comp p ht
  have hL {F : Bilinear × Tri → Tri} (h : ContDiffAt ℝ n F p) (x : Vec) :
      ContDiffAt ℝ n (fun q => F q x) p := by
    rw [← contDiffWithinAt_univ] at h ⊢
    exact (contDiffWithinAt_clm_apply (E := Vec) (F := Bilinear)).mp h x
  have h₁ := (hL ht v).clm_apply hw
  have h₂ := (hL ht w).clm_apply hv
  have h₃ := (swapLast.contDiff.contDiffAt.comp p (hL hs v)).clm_apply hw
  have hc : ContDiffAt ℝ n (fun _ : Bilinear × Tri => (1/2 : ℝ)) p := contDiffAt_const
  exact hi.clm_apply (hc.smul ((h₁.add h₂).sub h₃))

variable {ι : Type*} {l : Filter ι} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b u₀ δ : ℝ} {S : Set Y} {n : ℕ} {e : (ℝ × Y) ≃L[ℝ] Vec}
    {M : ι → Lorentz} {g : Vec → Bilinear} {D : Set Vec}

def chart (e : (ℝ × Y) ≃L[ℝ] Vec) (u₀ δ : ℝ) (z : ℝ × Y) :=
  e (u₀ - δ*z.1,z.2)

def sampled (e : (ℝ × Y) ≃L[ℝ] Vec) (u₀ δ : ℝ) (g : Vec → Bilinear) (t : ℝ) (x : Y) :=
  jet g (chart e u₀ δ (t,x))

theorem coefficients (h : MetricLimit M g l D) (hc : IsCompact S)
    (hm : MapsTo (chart e u₀ δ) (strip a b S) D)
    (hj : Jets l a b S n (fun i => sampled e u₀ δ (M i).g) (sampled e u₀ δ g)) :
    Jets l a b S n (fun i t x => (M i).Γ (chart e u₀ δ (t,x)))
      (post christoffel (sampled e u₀ δ g)) := by
  exact hj.smooth (φ := christoffel) hc (fun z hz => smooth_symbols (h.invertible (hm hz)) n)

end Vacuum.Flow.Optical
