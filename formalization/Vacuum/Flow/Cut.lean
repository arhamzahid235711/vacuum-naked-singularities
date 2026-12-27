module

public import Vacuum.Flow.Gram
public import Vacuum.Flow.Evaluation
public import Vacuum.Flow.Screen
public import Vacuum.Flow.Static

/-!
# Induced metric on a fixed optical cut

The metric jet is sampled in three space variables at fixed optical
time. The only factor that can be singular at second order is that
metric. Angular label coordinates need not be orthonormal.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Flow.Optical
open Geometry


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {e : (ℝ × Y) ≃L[ℝ] Vec} {δ a b u₀ t r σ : ℝ} {Γ : ℝ → Y → Symbol Vec}
variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol Vec} {n : ℕ}
  {L : Set X} {T : Set (ℝ × X)} {b₀ : X → Fin 2 → X}
  {g : ℝ × Y → Bilinear} {M : ι → ℝ × Y → Bilinear}

open Band (cylinder Patch TwoJets)

def induced (e : (ℝ × Y) ≃L[ℝ] Vec) (b₀ : X → Fin 2 → X)
    (g : ℝ × Y → Bilinear) (Z : ℝ → X → Phase Y) (z : ℝ × X) :=
  gram ((g (slice Z z),screen e Z z),b₀ z.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem sliced_of_bunch (h : Bunch a b K R (equation e δ Γ) p Z)
    (hm : MapsTo project R S) (ht : cylinder L ⊆ strip a b K) : Sliced L S (slice Z) :=
  ⟨fun _ hz => ⟨hz.1,hm (h.inside (ht hz))⟩,fun _ _ => rfl⟩

variable [FiniteDimensional ℝ X]

theorem frame_patch (hL : IsCompact L) (hv : Convex ℝ L) (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hr : r ∈ Icc (0:ℝ) 1) (hsig : 0 < σ) (hsu : σ ≤ 1) :
    Patch l L 0 σ (fun _ _ => r) (fun _ => r)
      (fun _ z => b₀ z.2) (fun z => b₀ z.2) := by
  let O := {z : ℝ × X | ContDiffAt ℝ 2 (b₀ ∘ Prod.snd) z}
  have ho : IsOpen O := isOpen_iff_mem_nhds.mpr
    (fun _ hy => ContDiffAt.eventually (show ContDiffAt ℝ 2 (b₀ ∘ Prod.snd) _ from hy) (by simp))
  have hi : cylinder L ⊆ O := fun z hz => (hb _ hz.2).comp z contDiffAt_snd
  obtain ⟨U,hU,hk,hu⟩ := exists_compact_between (isCompact_Icc.prod hL) ho hi
  have hd : Data l U 2 (fun _ => b₀ ∘ Prod.snd) (b₀ ∘ Prod.snd) :=
    Data.static fun z hz => by simpa only [Nat.cast_ofNat] using
      (show ContDiffAt ℝ 2 (b₀ ∘ Prod.snd) z from hu hz)
  exact hd.patch hU hL hv hk hr hsig hsu


variable [FiniteDimensional ℝ Y] [NeBot l]

theorem Crossing.induced (h : Crossing (n+3) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+3+1) G Γ)
    (hp : Data l K (n+3) P p) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K))
    (hL : IsCompact L) (hv : Convex ℝ L) (hl : cylinder L ⊆ interior T)
    (hr : r ∈ Icc (0:ℝ) 1) (hsig : 0 < σ) (hsu : σ ≤ 1)
    (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hg : Patch l S 0 σ (fun _ _ => r) (fun _ => r) M g) :
    Patch l L 0 σ (fun _ _ => r) (fun _ => r)
      (fun i => induced e b₀ (M i) (A i)) (induced e b₀ g Z) := by
  have hh := (h.slice hab hc hs hk hm hG hp ht hi).patch ht hL hv hl hr hsig hsu
  have hx := (h.screen hab hc hs hk hm hG hp ht hi).patch ht hL hv hl hr hsig hsu
  have hd := (hl.trans interior_subset).trans (hi.trans interior_subset)
  have hu := sliced_patch hg hh (sliced_of_bunch h.ref hm hd)
    (h.app.mono fun _ ha => sliced_of_bunch ha hm hd)
  have hv' := frame_patch (l := l) hL hv hb hr hsig hsu
  exact ((hu.pair hx).pair hv').post (φ := gram) fun _ _ => gram_smooth.contDiffAt

end Vacuum.Flow.Optical
