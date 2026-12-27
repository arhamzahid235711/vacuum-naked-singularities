module

public import Vacuum.Repair.LocalExistence
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spacetime derivatives and differentiation of localized energy
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

abbrev Spacetime := Event → ℝ

def cyl (T : ℝ) (p : Space) (R : ℝ) : Set Event :=
  {z | |z.1| < T ∧ ‖z.2-p‖ < R}

def atTime (F : Spacetime) (t : ℝ) : Scalar := fun x => F (t,x)

def td (F : Spacetime) (z : Event) : ℝ := deriv (fun t => F (t,z.2)) z.1

def sd (i : Index) (F : Spacetime) (z : Event) : ℝ := diff i (atTime F z.1) z.2

abbrev SmoothAt (F : Spacetime) (z : Event) := ContDiffAt ℝ ∞ F z

variable {T R t : ℝ} {p : Space} {F G : Spacetime} {z : Event}

lemma cyl_open (T : ℝ) (p : Space) (R : ℝ) : IsOpen (cyl T p R) :=
  (slab_open T).inter (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)

lemma smooth_time (h : SmoothAt F z) :
    ContDiffAt ℝ ∞ (fun t => F (t,z.2)) z.1 :=
  h.comp (f := fun t => (t,z.2)) z.1 (contDiffAt_id.prodMk contDiffAt_const)

lemma smooth_space (h : SmoothAt F z) :
    ContDiffAt ℝ ∞ (atTime F z.1) z.2 :=
  h.comp (f := fun x => (z.1,x)) z.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma has_td (h : SmoothAt F z) :
    HasDerivAt (fun t => F (t,z.2)) (td F z) z.1 :=
  ((smooth_time h).differentiableAt (by simp)).hasDerivAt

lemma td_mul (h : SmoothAt F z) (k : SmoothAt G z) :
    td (F*G) z = td F z*G z + F z*td G z :=
  ((has_td h).mul (has_td k)).deriv

lemma sd_mul (h : SmoothAt F z) (k : SmoothAt G z) (i : Index) :
    sd i (F*G) z = sd i F z*G z + F z*sd i G z := by
  have hh := ((smooth_space h).differentiableAt (by simp)).hasFDerivAt
  have hk := ((smooth_space k).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (atTime F z.1 * atTime G z.1) z.2 (axis i) = _
  rw [hh.mul hk |>.fderiv]
  simp [sd,diff,atTime]
  ring

def energyIn (p : Space) (R : ℝ) (F : Spacetime) (t : ℝ) : ℝ :=
  ∫ x in closedBall p R, F (t,x)

theorem energy_derivative (ht : |t| < T)
    (h : ∀ s : ℝ, |s| < T → ∀ x ∈ closedBall p R, SmoothAt F (s,x)) :
    HasDerivAt (energyIn p R F) (energyIn p R (td F) t) t := by
  let u : Set ℝ := {s | |s| < T}
  have hu : IsOpen u := isOpen_lt continuous_id.abs continuous_const
  have hk := isCompact_closedBall p R
  have hf : ContDiffOn ℝ 1 (Function.uncurry (atTime F)) (u ×ˢ closedBall p R) :=
    fun y hy => (contDiffAt_infty.mp (h _ hy.1 _ hy.2) 1).contDiffWithinAt
  have hg := (hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := atTime F)
    (hu.mem_nhds ht) hk hk.measure_lt_top.ne (Subset.refl _) hf).hasDerivAt
  have hp := ContDiffOn.fderiv_left (n := 0) hu hf
  have hi : IntegrableOn (fun x => fderiv ℝ (fun s => atTime F s x) t) (closedBall p R) :=
    ContinuousOn.integrableOn_compact hk (hp.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩))
  rw [ContinuousLinearMap.integral_apply hi 1] at hg
  exact hg


end Wave
end Vacuum.Repair
