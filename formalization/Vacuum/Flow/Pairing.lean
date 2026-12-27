module

public import Vacuum.Flow.Compatibility

/-!
# First variations of the metric pairings

The vanishing derivative of the angular null constraint supplies
the inhomogeneous term in the transport equation for orthogonality.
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

variable {C : Coeff} {γ U V : ℝ → Vec} {W H J : Vec} {s : Set ℝ}

theorem Compatible.along (h : Compatible g (γ t) C)
    (hp : HasDerivWithinAt γ W s t)
    (hu : HasDerivWithinAt U H s t) (hv : HasDerivWithinAt V J s t) :
    HasDerivWithinAt (fun r => g (γ r) (U r) (V r))
      (g (γ t) (H + C W (U t)) (V t) + g (γ t) (U t) (J + C W (V t))) s t := by
  have hd : HasDerivWithinAt (g ∘ γ) (fderiv ℝ g (γ t) W) s t :=
    h.diff.hasFDerivAt.comp_hasDerivWithinAt (l := g) (f := γ) t hp
  have hj := HasDerivWithinAt.clm_apply (F := Vec) (G := Covec) hd hu
  have he := HasDerivWithinAt.clm_apply (F := Vec) (G := ℝ) hj hv
  convert he using 1
  · rfl
  · rw [map_add,map_add]
    change g (γ t) H (V t) + g (γ t) (C W (U t)) (V t) +
      (g (γ t) (U t) J + g (γ t) (U t) (C W (V t))) =
      fderiv ℝ g (γ t) W (U t) (V t) + g (γ t) H (V t) + g (γ t) (U t) J
    rw [h.metric]
    ring

theorem Compatible.parallel (h : Compatible g (γ t) C)
    (hp : HasDerivWithinAt γ W s t)
    (hu : HasDerivWithinAt U (-C W (U t)) s t)
    (hv : HasDerivWithinAt V (-C W (V t)) s t) :
    HasDerivWithinAt (fun r => g (γ r) (U r) (V r)) 0 s t := by
  simpa using h.along hp hu hv

theorem preserve {φ : ℝ → ℝ} (ht : t ∈ Icc a b)
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt φ 0 (Icc a b) s) :
    φ t = φ a := by
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) hd (C := 0) (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [sub_eq_zero] using hh


theorem Compatible.angular {P V : X → Vec} {x : X}
    (h : Compatible g (P x) C) (hp : DifferentiableAt ℝ P x)
    (hv : DifferentiableAt ℝ V x)
    (hn : ∀ᶠ y in 𝓝 x, g (P y) (V y) (V y) = 0) (w : X) :
    g (P x) (V x) (fderiv ℝ V x w + C (V x) (fderiv ℝ P x w)) = 0 := by
  have hh : (fun y => (g ∘ P) y (V y) (V y)) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := hn
  have hd := Geometry.D_apply₂ (V := Vec) (W := Vec) (U := ℝ)
    w (h.diff.comp x hp) hv hv
  rw [Geometry.D_comp w h.diff hp] at hd
  have he : Geometry.D w (fun y => (g ∘ P) y (V y) (V y)) x = 0 := by
    unfold Geometry.D
    rw [hh.fderiv_eq,fderiv_const_apply]
    rfl
  rw [he] at hd
  simp only [Geometry.D,Function.comp_apply,h.metric] at hd
  rw [h.symm (C _ _) _,h.symm (fderiv ℝ V x w) _] at hd
  rw [map_add,h.torsion (V x)]
  linarith

end Vacuum.Flow.Optical
