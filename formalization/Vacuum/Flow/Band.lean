module

public import Vacuum.Flow.Cut
public import Vacuum.Flow.Transfer

/-!
# From optical crossing to the normalized optical profile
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

def profile (e : (ℝ × Y) ≃L[ℝ] Vec) (b₀ : X → Fin 2 → X)
    (g : ℝ × Y → Bilinear) (Z : ℝ → X → Phase Y) (z : ℝ × X) :=
  normalize (Optical.induced e b₀ g Z z,clock Z z)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [NeBot l]

theorem Crossing.profile (h : Crossing (n+3) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+3+1) G Γ)
    (hp : Data l K (n+3) P p) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K))
    (hL : IsCompact L) (hv : Convex ℝ L) (hl : cylinder L ⊆ interior T)
    (hr : r ∈ Icc (0:ℝ) 1) (hsig : 0 < σ) (hsu : σ ≤ 1)
    (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hg : Patch l S 0 σ (fun _ _ => r) (fun _ => r) M g)
    (hd : ∀ z ∈ cylinder L, (Optical.induced e b₀ g Z z).PosDef)
    (hs₀ : ∀ z ∈ cylinder L, 0 < clock Z z) :
    Patch l L 0 σ (fun _ _ => r) (fun _ => r)
      (fun i => profile e b₀ (M i) (A i)) (profile e b₀ g Z) := by
  have hh := h.induced hab hc hs hk hm hG hp ht hi hL hv hl hr hsig hsu hb hg
  have hx := (h.distance (n := n+1) hab hc hs hk hm hG hp ht hi).patch
    ht hL hv hl hr hsig hsu
  exact (hh.pair hx).post (φ := normalize)
    fun z hz => normalize_reg (hd z hz).det_pos (hs₀ z hz)


def shift (α β r : ℝ) (Z : ℝ → X → Phase Y) (x : X) :=
  rescale α β (clock Z (r,x))

def atDistance (e : (ℝ × Y) ≃L[ℝ] Vec) (b₀ : X → Fin 2 → X)
    (α β : ℝ) (g : ℝ × Y → Bilinear) (Z : ℝ → X → Phase Y) :=
  profile e b₀ g Z ∘ Clock.undo (rescale α β ∘ clock Z)

theorem Crossing.band (h : Crossing (n+3) l a b K R e u₀ δ G Γ P p A Z)
    (hab : a ≤ b) (hc : IsCompact R) (hs : Convex ℝ R) (hk : IsCompact K)
    (hm : MapsTo project R S) (hG : Jets l a b S (n+3+1) G Γ)
    (hp : Data l K (n+3) P p) (ht : IsCompact T) (hi : T ⊆ interior (strip a b K))
    (hL : IsCompact L) (hv : Convex ℝ L) (hl : cylinder L ⊆ interior T)
    (hr : r ∈ Icc (0:ℝ) 1) (hsig : 0 < σ) (hsu : σ ≤ 1)
    (hb : ∀ x ∈ L, ContDiffAt ℝ 2 b₀ x)
    (hg : Patch l S 0 σ (fun _ _ => r) (fun _ => r) M g)
    (hd : ∀ z ∈ cylinder L, (Optical.induced e b₀ g Z z).PosDef)
    (hs₀ : ∀ z ∈ cylinder L, 0 < clock Z z)
    {α β : ℝ} (hw : α < β)
    (he : ∀ x ∈ L, (Z 0 x).1.2 < α ∧ β < (Z 1 x).1.2)
    (hf : ∀ x ∈ L, (Z r x).1.2 ∈ Ioo α β) :
    ∃ C D, TwoJets l L C D σ (fun i => shift α β r (A i)) (shift α β r Z)
      (fun i => atDistance e b₀ α β (M i) (A i)) (atDistance e b₀ α β g Z) := by
  obtain ⟨B,hB⟩ := (h.profile hab hc hs hk hm hG hp ht hi hL hv hl hr hsig hsu
    hb hg hd hs₀).estimates
  exact h.transfer (n := n+1) hab hc hs hk hm hG hp hL hv
    ((hl.trans interior_subset).trans hi) hw he hB hf

end Vacuum.Flow.Optical
