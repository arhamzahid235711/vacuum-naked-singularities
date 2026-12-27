module

public import Vacuum.Exterior.PolarLipschitz
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Differentiation of the stationary inverse through the last angular order
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

namespace Resolvent

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {K : Set X} {C d : ℝ}

def mass (C d t : ℝ) := C * Real.exp (-d*t)

def total (F : ℝ × X → E) (x : X) := ∫ t in Ioi 0, F (t,x)

def partialX (F : ℝ × X → E) (z : ℝ × X) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ X)

def bounded (F : ℝ × X → E) (n : ℕ) (K : Set X) (C d : ℝ) :=
  ∀ j ≤ n, ∀ t > (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y => F (t,y)) x‖ ≤ mass C d t

def regular (F : ℝ × X → E) (n : ℕ) :=
  ∀ t > (0:ℝ), ∀ x, ContDiffAt ℝ n F (t,x)

variable {F : ℝ × X → E}

theorem regular.meas (hf : regular F n) (x : X) :
    AEStronglyMeasurable (fun t => F (t,x)) (volume.restrict (Ioi (0:ℝ))) := by
  have h : ContinuousOn (fun t => F (t,x)) (Ioi 0) :=
    fun t ht => ((hf _ ht x).continuousAt.comp (f := fun a => (a,x))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  exact h.aestronglyMeasurable measurableSet_Ioi

theorem int (hd : 0 < d) (C : ℝ) :
    Integrable (mass C d) (volume.restrict (Ioi (0:ℝ))) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).const_mul C

theorem integrable (hd : 0 < d) (hf : regular F n) (hb : bounded F n K C d) {x : X}
    (hx : x ∈ K) : IntegrableOn (fun t => F (t,x)) (Ioi (0:ℝ)) := by
  apply (int hd C).mono' (hf.meas x)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le _) t ht x hx

theorem regular.partial (hf : regular F (n+1)) : regular (partialX F) n := by
  intro t ht x
  have ha : ContDiffAt ℝ n (fderiv ℝ F) (t,x) := (hf _ ht _).fderiv_right (by simp)
  exact ha.clm_comp contDiffAt_const


theorem slice (hf : regular F (n+1)) {t : ℝ} (ht : 0 < t) (x : X) :
    HasFDerivAt (fun y => F (t,y)) (partialX F (t,x)) x := by
  have ha : HasFDerivAt (fun z : X => (t,z)) (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  exact ((hf t ht x).differentiableAt (by simp)).hasFDerivAt.comp x ha

theorem bounded.partial (hb : bounded F (n+1) K C d) (hf : regular F (n+1)) :
    bounded (partialX F) n K C d := by
  intro j hj t ht x hx
  rw [show (fun y => partialX F (t,y)) = fderiv ℝ (fun y => F (t,y)) from
    funext (fun y => (slice hf ht y).fderiv.symm),norm_iteratedFDeriv_fderiv]
  exact hb _ (Nat.succ_le_succ hj) t ht x hx

theorem derivative (hf : regular F (n+1)) (hb : bounded F (n+1) K C d) (hd : 0 < d)
    {x : X} (hx : x ∈ interior K) :
    HasFDerivAt (total F) (total (partialX F) x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => F (t,x)) (F' := fun x t => partialX F (t,x))
    (𝕜 := ℝ) (mem_interior_iff_mem_nhds.mp hx)
    (Eventually.of_forall hf.meas) (integrable hd hf hb (interior_subset hx))
    (hf.partial.meas x) ?_ (int hd C) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    simpa only [norm_iteratedFDeriv_zero] using
      hb.partial hf 0 (Nat.zero_le _) t ht y hy
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact fun y _ => slice hf ht y

theorem smooth (hf : regular F n) (hb : bounded F n K C d) (hd : 0 < d) :
    ContDiffOn ℝ n (total F) (interior K) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_of_dominated (F := fun x t => F (t,x)) (Eventually.of_forall hf.meas)
      ?_ (int hd C) ?_
    · filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [norm_iteratedFDeriv_zero] using hb 0 le_rfl t ht y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hf t ht x).continuousAt.comp (f := fun y => (t,y))
      (continuous_const.prodMk continuous_id).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun _ hx => (derivative hf hb hd hx).differentiableAt.differentiableWithinAt,
      by simp, (ih hf.partial (hb.partial hf)).congr (fun _ hx => (derivative hf hb hd hx).fderiv)⟩

end Resolvent
end Forward
end Vacuum.Exterior
