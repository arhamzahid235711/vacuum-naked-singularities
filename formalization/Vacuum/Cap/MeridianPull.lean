module

public import Vacuum.Cap.Meridian

/-!
Passage of the marked drift and metric to the angular atlas
of the shell estimates, including the differential of the
transition on its full domain.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Meridian

open Geometry Spin Spherical Round Global Exterior Rotation Instability Set Filter
open scoped Topology Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def linearLift (s : ℝ) : Point →L[ℝ] Label :=
  LinearMap.toContinuousLinearMap
    { toFun := lift s
      map_add' := by
        intro a b
        ext i
        fin_cases i <;> simp [lift] <;> ring
      map_smul' := by
        intro c z
        ext i
        fin_cases i <;> simp [lift] <;> ring }

variable {s : ℝ} (hs : s^2 = 1)
include hs

theorem neg_pole : (-s)^2 = 1 := by rw [neg_sq,hs]

theorem mark_spatial (y : Label) (i : Fin 3) :
    (skyChart (origin s) y).val i.succ = Rotation.sky s y i := by
  rw [marked hs]
  fin_cases i <;> rfl

theorem mark_cross {y : Label} (hy : y ≠ 0) :
    skyChart (origin s) y = skyChart (origin (-s)) (inversion y) := by
  apply Subtype.ext
  ext i
  cases i using Fin.cases with
  | zero => rw [marked hs,marked (neg_pole hs)]; rfl
  | succ j => rw [mark_spatial hs,mark_spatial (neg_pole hs),inverted_sky hy]

theorem self (y : Label) :
    unchart (origin s) (skyChart (origin s) y) = y := by
  have h : 1+s*lat s y = 2*w y := by
    rw [lat,← mul_assoc,← sq,hs]
    ring
  have hp := w_pos y
  ext i
  unfold unchart
  rw [reflect hs,marked hs]
  fin_cases i <;> simp [h] <;> field_simp

theorem on_overlap {y : Label} (hy : y ≠ 0) :
    transition id (origin s) (origin (-s)) y = inversion y := by
  change unchart _ (skyChart (origin s) y) = _
  rw [mark_cross hs hy,self (neg_pole hs)]

theorem lift_nonzero {z : Point} (hz : z ∈ punctured) : lift s z ≠ 0 := by
  have hr : 0 < radialSq z := hz
  intro he
  have hh := radius hs z
  rw [he,show r2 0 = 0 by simp [r2]] at hh
  linarith

theorem through {z : Point} (hz : z ∈ punctured) :
    skyChart (origin s) (lift s z) =
      skyChart (origin (-s)) (lift (-s) (Round.invert z)) := by
  rw [mark_cross hs (lift_nonzero hs hz),crossover hs]

theorem through_D {z : Point} (hz : z ∈ punctured) (v : Point) :
    fderiv ℝ (transition id (origin s) (origin (-s))) (lift s z) (lift s v) =
      lift (-s) (fderiv ℝ Round.invert z v) := by
  have hx := lift_nonzero hs hz
  have he : transition id (origin s) (origin (-s)) =ᶠ[𝓝 (lift s z)] inversion :=
    (eventually_ne_nhds hx).mono fun _ hy => on_overlap hs hy
  rw [he.fderiv_eq]
  have hc : inversion ∘ linearLift s = linearLift (-s) ∘ Round.invert :=
    funext (crossover hs)
  have hf := congrArg (fun F : Point → Label => fderiv ℝ F z) hc
  change fderiv ℝ (inversion ∘ linearLift s) z =
    fderiv ℝ (linearLift (-s) ∘ Round.invert) z at hf
  have hx' : linearLift s z ≠ 0 := hx
  rw [fderiv_comp z ((inversion_smooth hx' 1).differentiableAt one_ne_zero)
      (linearLift s).differentiableAt,
    fderiv_comp z (linearLift (-s)).differentiableAt
      ((invert_reg hz 1).differentiableAt one_ne_zero),
    (linearLift s).fderiv,(linearLift (-s)).fderiv] at hf
  exact DFunLike.congr_fun hf v

def metric (A : Cut) (s : ℝ) (z v t : Point) : ℝ :=
  Instability.form (A.g (origin s) (lift s z)) (lift s v) (lift s t)

def velocity (A : Cut) (s : ℝ) (z : Point) : Point :=
  drop s (A.b (origin s) (lift s z))

variable {A : Cut} {n : ℕ}

theorem pull_metric (h : A.valid n) {z : Point} (hz : z ∈ punctured) (v t : Point) :
    metric A s z v t =
      metric A (-s) (Round.invert z) (fderiv ℝ Round.invert z v) (fderiv ℝ Round.invert z t) := by
  have hp := h.1 _ _ _ _ (through hs hz)
  have hh := hp.2.2 (lift s v) (lift s t)
  rw [through_D hs hz,through_D hs hz] at hh
  exact hh

theorem pull_velocity (h : A.valid n) {z : Point} (hz : z ∈ punctured) :
    fderiv ℝ Round.invert z (velocity A s z) = velocity A (-s) (Round.invert z) := by
  have hp := h.1 _ _ _ _ (through hs hz)
  have hh := through_D hs hz (velocity A s z)
  rw [velocity,lift_drop hs,hp.2.1] at hh
  unfold velocity
  rw [hh,drop_lift (neg_pole hs)]

omit hs in
theorem regular_velocity (h : A.valid n) (z : Point) : ContDiffAt ℝ n (velocity A s) z := by
  have hr : ContDiffAt ℝ n (lift s) z := (linearLift s).contDiff.contDiffAt
  have hd : ContDiff ℝ n (drop s) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [drop] <;> fun_prop
  exact hd.contDiffAt.comp z (((h.2 _ _).2.2).comp z hr)

omit hs in
theorem regular_metric (h : A.valid n) (z v t : Point) :
    ContDiffAt ℝ n (fun y => metric A s y v t) z := by
  have hr : ContDiffAt ℝ n (lift s) z := (linearLift s).contDiff.contDiffAt
  have hg := (h.2 (origin s) (lift s z)).2.1.comp z hr
  unfold metric Instability.form
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  let L : Screen →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hh := L.toContinuousLinearMap.contDiff.contDiffAt.comp z hg
  exact (hh.mul contDiffAt_const).mul contDiffAt_const

end Vacuum.Cap.Meridian
