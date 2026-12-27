module

public import Vacuum.Flow.Tangent

/-!
# Identification of the induced metric at fixed affine distance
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

open Clock

def cutOf (g : Vec → Bilinear) (b₀ : X → Fin 2 → X) (P : ℝ × X → Vec)
    (z : ℝ × X) : Screen :=
  fun i j => g (P z) (fderiv ℝ P z (0,b₀ z.2 i)) (fderiv ℝ P z (0,b₀ z.2 j))

variable [CompleteSpace Y] {z : ℝ × X} {φ : ℝ × X → ℝ × X}

theorem identify (h : Bunch a b K R (equation e δ Γ) p Z)
    (ha : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x))
    (hc : ConnectionOn g e u₀ δ a b S Γ) (hm : MapsTo project R S)
    (hn : Initial g e u₀ δ a K p)
    (hf : Field a b R (equation e δ Γ)) (hr : IsCompact R) (hv : Convex ℝ R)
    (hp : ∀ x ∈ K, DifferentiableAt ℝ p x)
    (hz : φ z ∈ interior (strip a b K))
    (hd : DifferentiableAt ℝ (slice Z) (φ z)) (hφ : DifferentiableAt ℝ φ z)
    (hu : (φ z).2 = z.2) (hj : ∀ w, (fderiv ℝ φ z (0,w)).2 = w)
    (b₀ : X → Fin 2 → X) :
    induced e b₀ (g ∘ chart e u₀ δ) Z (φ z) =
      cutOf g b₀ (location e u₀ δ Z ∘ φ) z := by
  have ht := (interior_subset hz).1
  have hk := (interior_subset hz).2
  have hx : (φ z).2 ∈ interior K := by
    rw [strip,interior_prod_eq] at hz
    exact hz.2
  have hg := hc ((φ z).1,(Z (φ z).1 (φ z).2).1.1) ⟨ht,hm (h.mem ht hk)⟩
  have hp' := location_diff (e := e) (u₀ := u₀) (δ := δ) hd
  have ha' := (h.differentiate (ht.1.trans ht.2) hf hr hv hx
    (hp _ hk).hasFDerivAt).1 _ ht
  have hv' := location_time h hz hp'
  have he (w : X) := decompose hp' hφ w (hj w)
  have ho (w : X) := orthogonal h ha hc hm hn hf hr hv hp ht hx w
  have hn' := null h ha hc hm hn ht hk
  ext i j
  obtain ⟨c,hc'⟩ := he (b₀ z.2 i)
  obtain ⟨d,hd'⟩ := he (b₀ z.2 j)
  unfold cutOf
  rw [hc',hd',hv',location_label hp' ha',location_label hp' ha']
  have hs := (hg.symm _ _).trans (ho (b₀ z.2 i))
  refine Eq.trans ?_ (pair_screen hn' hs (ho (b₀ z.2 j)) c d).symm
  change _ = g _ (screen e Z (φ z) (b₀ z.2 i)) (screen e Z (φ z) (b₀ z.2 j))
  unfold induced gram
  rw [← hu]
  rfl

end Vacuum.Flow.Optical
