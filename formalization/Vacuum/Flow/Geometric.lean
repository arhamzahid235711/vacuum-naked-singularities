module

public import Vacuum.Flow.Physical

/-!
# The physical affine profiles and the moving front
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

theorem Crossing.geometric (h : Crossing (n+3) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+3+1) G Γ)
    (hp : Data l K (n+3) P p) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K))
    (hL : IsCompact L) (hv : Convex ℝ L) (hl : cylinder L ⊆ interior T)
    (hr : r ∈ Icc (0:ℝ) 1) (hsig : 0 < σ) (hsu : σ ≤ 1)
    (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hg : Patch l S 0 σ (fun _ _ => r) (fun _ => r) (fun i => (M i).g ∘ chart e u₀ δ) (g ∘ chart e u₀ δ))
    (hd : ∀ z ∈ cylinder L, (Optical.induced e b₀ (g ∘ chart e u₀ δ) Z z).PosDef)
    (hs₀ : ∀ z ∈ cylinder L, 0 < clock Z z)
    {α β : ℝ} (hw : α < β)
    (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2)
    (hf : ∀ x ∈ L, (Z r x).1.2 ∈ Ioo α β)
    (hj : ConnectionOn g e u₀ δ a b S Γ)
    (hJ : ∀ᶠ i in l, ConnectionOn (M i).g e u₀ δ a b S (G i))
    (hn : Initial g e u₀ δ a K p)
    (hN : ∀ᶠ i in l, Initial (M i).g e u₀ δ a K (P i)) :
    ∃ C D, TwoJets l L C D σ (fun i => shift α β r (A i)) (shift α β r Z)
      (fun i => physical (M i).g e u₀ δ α β b₀ (A i)) (physical g e u₀ δ α β b₀ Z) := by
  let _ := FiniteDimensional.completeSpace ℝ X
  let _ := FiniteDimensional.completeSpace ℝ Y
  have hu := h.slice hab hc hs hk hm hG hp ht hi
  obtain ⟨hu₀,huᵢ⟩ := hu.classical ht
  simp only [Nat.cast_ofNat] at hu₀ huᵢ
  have hL' := (hl.trans interior_subset).trans hi
  obtain ⟨_,_,hs'⟩ := h.stable (n := n+1) hab hc hs hk hm hG hp hL hv hL' hw he
  obtain ⟨C,D,hD⟩ := h.band hab hc hs hk hm hG hp ht hi hL hv hl hr hsig hsu hb hg
    hd hs₀ hw he hf
  have hg' := (hG.map hc hm (law_smooth e δ _)).fields
  refine ⟨C,D,hD.congr (physical_germ h.ref h.affine hj hm hn hg'.ref hc hs
    hp.diff.1 hs'.ref hw hL' b₀ (fun z hz => hu₀ z (hl hz))) ?_⟩
  filter_upwards [huᵢ,h.app,h.affine_app,hJ,hN,hg'.app,hp.diff.2,hs'.app] with
    i hi hai hfi hgi hni hf' hp' hs''
  exact physical_germ hai hfi hgi hm hni hf' hc hs hp' hs'' hw hL' b₀
    (fun z hz => hi z (hl hz))

end Vacuum.Flow.Optical
