module

public import Vacuum.Flow.Identify
public import Vacuum.Band.Replace

/-!
# Agreement with cuts of the actual affine parametrization

The equality holds on neighborhoods. This includes points over
the boundary of the label set and at both ends of the closed band.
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
open Band (cylinder)
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def param (e : (ℝ × Y) ≃L[ℝ] Vec) (u₀ δ α β : ℝ) (Z : ℝ → X → Phase Y) :=
  location e u₀ δ Z ∘ undo (rescale α β ∘ clock Z)

def physical (g : Vec → Bilinear) (e : (ℝ × Y) ≃L[ℝ] Vec)
    (u₀ δ α β : ℝ) (b₀ : X → Fin 2 → X) (Z : ℝ → X → Phase Y) (z : ℝ × X) :=
  normalize (cutOf g b₀ (param e u₀ δ α β Z) z,α + (β-α)*z.1)

variable [CompleteSpace X] [CompleteSpace Y] {α β m B : ℝ}

theorem physical_germ (h : Bunch a b K R (equation e δ Γ) p Z)
    (ha : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x))
    (hc : ConnectionOn g e u₀ δ a b S Γ) (hm : MapsTo project R S)
    (hn : Initial g e u₀ δ a K p)
    (hf : Field a b R (equation e δ Γ)) (hr : IsCompact R) (hv : Convex ℝ R)
    (hp : ∀ x ∈ K, DifferentiableAt ℝ p x)
    (hv₀ : Valid L m B (rescale α β ∘ clock Z)) (hw : α < β)
    (hl : cylinder L ⊆ interior (strip a b K)) (b₀ : X → Fin 2 → X)
    (hx : ∀ z ∈ cylinder L, ContDiffAt ℝ 2 (slice Z) z) :
    Band.Germs L (atDistance e b₀ α β (g ∘ chart e u₀ δ) Z)
      (physical g e u₀ δ α β b₀ Z) := by
  let H := rescale α β ∘ clock Z
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hv₀.full hz
  obtain ⟨hu,_,hu'⟩ := undo_local (hv₀.correct hy)
  have he : Tendsto (undo H) (𝓝 (change H y)) (𝓝 y) := by
    have hη := hu.continuousAt.tendsto
    rw [undo_change (hv₀.correct hy)] at hη
    exact hη
  filter_upwards [hu',he.eventually ((hx y hy).eventually (by simp)),
    he.eventually (isOpen_interior.eventually_mem (hl hy))] with z hz hd hk
  obtain ⟨_,hj,_⟩ := undo_local hz.1
  rw [hz.2] at hj
  have hu := congrArg Prod.snd hz.2
  have hu' : ∀ w, (fderiv ℝ (undo H) z (0,w)).2 = w := by
    intro w
    rw [hj.fderiv]
    rfl
  have hg := identify h ha hc hm hn hf hr hv hp hk (hd.differentiableAt (by norm_num))
    hj.differentiableAt hu hu' b₀
  have ht : (clock Z (undo H z) - α)/(β-α) = z.1 := congrArg Prod.fst hz.2
  have ht' : clock Z (undo H z) = α + (β-α)*z.1 := by
    linarith [(div_eq_iff (sub_pos.mpr hw).ne').mp ht]
  exact congrArg normalize (Prod.ext hg ht')

end Vacuum.Flow.Optical
