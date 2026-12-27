module

public import Vacuum.Flow.Pairing
public import Vacuum.Flow.Screen

/-!
# Commutation for angular variations of the transverse equation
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

variable {x : X}

def positionMap (e : (ℝ × Y) ≃L[ℝ] Vec) :=
  (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y)).comp project

def speedMap (e : (ℝ × Y) ≃L[ℝ] Vec) :=
  (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y)).comp speedRow

theorem path_label (hz : DifferentiableAt ℝ (Z t) x) :
    HasFDerivAt (fun x => path e u₀ δ t (Z t x)) (screen e Z (t,x)) x := by
  have hc := (hasFDerivAt_const (u₀ - δ*t) x).prodMk hz.hasFDerivAt.fst.fst
  exact e.toContinuousLinearMap.hasFDerivAt.comp x hc

theorem speed_label (hz : DifferentiableAt ℝ (Z t) x) :
    HasFDerivAt (fun x => velocity e δ (Z t x))
      ((speedMap e).comp (fderiv ℝ (Z t) x)) x := by
  have hc := (hasFDerivAt_const (-δ) x).prodMk hz.hasFDerivAt.snd.fst
  exact e.toContinuousLinearMap.hasFDerivAt.comp x hc

theorem velocity_identity {z : Phase Y}
    (hd : DifferentiableAt ℝ (equation e δ Γ t) z) :
    (positionMap e).comp (Flow.D (equation e δ Γ) t z) = speedMap e := by
  have hj := (positionMap e).hasFDerivAt.comp z hd.hasFDerivAt
  rw [show positionMap e ∘ equation e δ Γ t = speedMap e from rfl] at hj
  exact hj.unique (speedMap e).hasFDerivAt


theorem screen_time (h : Bunch a b K R (equation e δ Γ) p Z)
    (hf : Field a b R (equation e δ Γ)) (hx : x ∈ K) (ht : t ∈ Icc a b)
    (hv : variation (fun t => Flow.D (equation e δ Γ) t (Z t x))
      (fun t => fderiv ℝ (Z t) x) a b) (w : X) :
    HasDerivWithinAt (fun t => screen e Z (t,x) w)
      (((speedMap e).comp (fderiv ℝ (Z t) x)) w) (Icc a b) t := by
  have hd := hf.diff _ ht _ (h.mem ht hx)
  rw [← velocity_identity hd]
  exact (positionMap e).hasFDerivAt.comp_hasDerivWithinAt _ (hv.apply w t ht)

end Vacuum.Flow.Optical
