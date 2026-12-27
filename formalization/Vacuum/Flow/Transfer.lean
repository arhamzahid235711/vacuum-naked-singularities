module

public import Vacuum.Flow.Distance
public import Vacuum.Clock.Moving

/-!
# Transfer through the affine clock solved from the connection

Only the reference rays must cross the two ends of the band
strictly. The singularity exponent is preserved.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

variable {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : (ℝ × Y) ≃L[ℝ] E} {δ a b u₀ t : ℝ}
    {Γ : ℝ → Y → Symbol E} {y : ℝ → Phase Y}

variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol E} {n : ℕ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Band Clock

theorem Crossing.transfer [NeBot l] (h : Crossing (n+2) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+2+1) G Γ)
    (hp : Data l K (n+2) P p) {L : Set X}
    (hl : IsCompact L) (hv : Convex ℝ L)
    (ht : cylinder L ⊆ interior (strip a b K))
    {α β : ℝ} (hw : α < β) (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2)
    {B D σ : ℝ} {d : ι → X → ℝ} {c : X → ℝ} {Q : ι → ℝ × X → V} {q : ℝ × X → V}
    (hq : TwoJets l L B D σ d c Q q)
    (hi : ∀ x ∈ L, (Z (c x) x).1.2 ∈ Ioo α β) :
    ∃ B' D', TwoJets l L B' D' σ
      (fun i => imageCut (rescale α β ∘ clock (A i)) (d i))
      (imageCut (rescale α β ∘ clock Z) c)
      (fun i => Q i ∘ undo (rescale α β ∘ clock (A i)))
      (q ∘ undo (rescale α β ∘ clock Z)) := by
  obtain ⟨m,M,s⟩ := h.stable hab hc hs hk hm hG hp hl hv ht hw he
  have hf : ∀ x ∈ L, imageCut (rescale α β ∘ clock Z) c x ∈ Ioo (0:ℝ) 1 := by
    intro x hx
    exact ⟨div_pos (sub_pos.mpr (hi _ hx).1) (sub_pos.mpr hw),
      (div_lt_one (sub_pos.mpr hw)).mpr (sub_lt_sub_right (hi _ hx).2 _)⟩
  obtain ⟨B',hB⟩ := s.moving hq hf
  exact ⟨B',_,hB⟩

end Vacuum.Flow.Optical
