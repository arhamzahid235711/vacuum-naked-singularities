module

public import Vacuum.Flow.Normal
public import Vacuum.Flow.Band

/-!
# The two partial derivatives of the optical parametrization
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

def location (e : (ℝ × Y) ≃L[ℝ] Vec) (u₀ δ : ℝ)
    (Z : ℝ → X → Phase Y) (z : ℝ × X) := chart e u₀ δ (slice Z z)

theorem location_diff {z : ℝ × X} (hd : DifferentiableAt ℝ (slice Z) z) :
    DifferentiableAt ℝ (location e u₀ δ Z) z := by
  have hc : Differentiable ℝ (chart e u₀ δ) := by unfold chart; fun_prop
  exact (hc _).comp z hd

variable {z : ℝ × X}

theorem location_time (h : Bunch a b K R (equation e δ Γ) p Z)
    (hz : z ∈ interior (strip a b K))
    (hd : DifferentiableAt ℝ (location e u₀ δ Z) z) :
    fderiv ℝ (location e u₀ δ Z) z (1,0) = velocity e δ (Z z.1 z.2) := by
  have h' := interior_subset hz
  have hp := path_derivative (h.solution _ h'.2) h'.1 u₀
  rw [strip,interior_prod_eq] at hz
  have hr : HasDerivAt (fun t => (t,z.2)) ((1:ℝ),(0:X)) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (hd.hasFDerivAt.comp_hasDerivAt (l := location e u₀ δ Z) (f := fun t => (t,z.2)) z.1 hr).unique
    (hp.hasDerivAt (mem_interior_iff_mem_nhds.mp hz.1))

theorem location_label (hd : DifferentiableAt ℝ (location e u₀ δ Z) z)
    (hx : DifferentiableAt ℝ (Z z.1) z.2) (w : X) :
    fderiv ℝ (location e u₀ δ Z) z (0,w) = screen e Z z w := by
  have ht : HasFDerivAt (fun x => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ X) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id ..)
  have hp := path_label (δ := δ) (e := e) (u₀ := u₀) hx
  exact DFunLike.congr_fun ((hd.hasFDerivAt.comp (g := location e u₀ δ Z)
    (f := fun x => (z.1,x)) z.2 ht).unique hp) w


theorem decompose {P : ℝ × X → Vec} {φ : ℝ × X → ℝ × X}
    (hd : DifferentiableAt ℝ P (φ z)) (hf : DifferentiableAt ℝ φ z)
    (w : X) (hh : (fderiv ℝ φ z (0,w)).2 = w) :
    ∃ c : ℝ, fderiv ℝ (P ∘ φ) z (0,w) =
      c • fderiv ℝ P (φ z) (1,0) + fderiv ℝ P (φ z) (0,w) := by
  let s := fderiv ℝ φ z (0,w)
  have he : s = s.1 • ((1:ℝ),(0:X)) + (0,w) := by
    ext1
    · simp
    · simpa using hh
  refine ⟨s.1,?_⟩
  rw [fderiv_comp _ hd hf,ContinuousLinearMap.comp_apply]
  exact (congrArg (fderiv ℝ P (φ z)) he).trans (by rw [map_add,map_smul])

theorem pair_screen {m : Bilinear} {V H J : Vec} (h : m V V = 0)
    (hh : m H V = 0) (hj : m V J = 0) (c d : ℝ) :
    m (c • V + H) (d • V + J) = m H J := by
  simp [h,hh,hj]

end Vacuum.Flow.Optical
