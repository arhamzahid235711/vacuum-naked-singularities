module

public import Vacuum.Splice.Coordinates
public import Vacuum.Flow.CrossingBand

/-!
# Compactified cut profiles from marked parametrizations

The spacetime curves are compared before taking a derivative.
A change of the radial coordinate alone contributes no angular
term to the derivative at fixed radius.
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

open Splice
open Band (cylinder Patch TwoJets Profile)
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

variable {α β : ℝ} {U : ℝ × X → Vec} {f : ℝ × X → Profile}
    {F : ι → ℝ × X → Profile}


def compactCut (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (U : ℝ × X → Vec) (z : ℝ × X) :=
  normalize (cutOf g b₀ U z,Vacuum.Optical.affine z.1)

/-- Both equalities refer to one and the same spacetime. -/
def Represents (K : Set X) (α β : ℝ) (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (V : ℝ × X → Vec) (f : ℝ × X → Profile) :=
  ∃ U : ℝ × X → Vec, Agrees (middle K α β) (localize α β) U V ∧
    ∀ z ∈ middle K α β, f =ᶠ[𝓝 z] compactCut g b₀ U

theorem local_deriv {z : ℝ × X} (hz : z.1 ∈ Ioo (0:ℝ) 1) (w : X) :
    DifferentiableAt ℝ (localize α β) z ∧ fderiv ℝ (localize α β) z (0,w) = (0,w) := by
  have hd : DifferentiableAt ℝ (localize α β) z := by
    have hh := sub_pos.mpr hz.2
    unfold localize rescale Vacuum.Optical.affine
    fun_prop (disch := exact hh.ne')
  have ht : HasFDerivAt (fun x => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ X) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id ..)
  have hu : HasFDerivAt (fun x => (rescale α β (Vacuum.Optical.affine z.1),x))
      (ContinuousLinearMap.inr ℝ ℝ X) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id ..)
  have hh := (hd.hasFDerivAt.comp (g := localize α β) (f := fun x => (z.1,x)) z.2 ht).unique hu
  exact ⟨hd,DFunLike.congr_fun hh w⟩


theorem Represents.agrees (h : Represents K α β g b₀ (param e u₀ δ α β Z) f)
    (hk : IsCompact K) (hα : 0 < α) (hab : α < β) :
    Agrees (middle K α β) (localize α β) f (physical g e u₀ δ α β b₀ Z) := by
  obtain ⟨U,hh,he⟩ := h
  have hw := place_window hk hα hab
  intro z hz
  have ht := (inverse_time hα hab hz.1).1
  filter_upwards [he _ hz,hh _ hz,hw.germ hz hh,
    continuousAt_fst.eventually (isOpen_Ioo.eventually_mem ht)] with w hj hu hd hv
  rw [hj]
  refine congrArg normalize (Prod.ext ?_ ?_)
  · let V := param e u₀ δ α β Z
    have hvec (x : X) : fderiv ℝ U w (0,x) = fderiv ℝ V (localize α β w) (0,x) := by
      rw [hd,ContinuousLinearMap.comp_apply,(local_deriv hv _).2]
    ext i j
    change g (U w) (fderiv ℝ U w (0,b₀ w.2 i)) (fderiv ℝ U w (0,b₀ w.2 j)) = _
    rw [hu,hvec,hvec]
    rfl
  · exact (linear_rescale hab _).symm

end Vacuum.Flow.Optical
