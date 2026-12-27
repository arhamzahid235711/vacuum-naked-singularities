module

public import Vacuum.Repair.TangentLaw

/-!
# Intrinsic partial derivatives and their commutation on local open sets
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

abbrev Axis := Option Index

def direction : Axis → Event
  | none => (1,0)
  | some k => (0,axis k)

def del (d : Axis) (F : Spacetime) (z : Event) : ℝ := fderiv ℝ F z (direction d)

def iter : List Axis → Spacetime → Spacetime
  | [], F => F
  | i::w, F => del i (iter w F)

variable {z : Event} {F G : Spacetime}

lemma del_smooth (h : SmoothAt F z) (d : Axis) : SmoothAt (del d F) z :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

lemma del_congr (d : Axis) (h : F =ᶠ[𝓝 z] G) : del d F z = del d G z :=
  congrArg (fun l : Event →L[ℝ] ℝ => l (direction d)) h.fderiv_eq

lemma del_time (h : SmoothAt F z) : del none F z = td F z := by
  have hh := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f:=fun t => (t,z.2)) z.1 (HasDerivAt.prodMk (hasDerivAt_id' z.1)
      (hasDerivAt_const z.1 z.2))
  exact hh.deriv.symm

lemma del_space (h : SmoothAt F z) (k : Index) : del (some k) F z = sd k F z := by
  have hh := (h.differentiableAt (by simp)).hasFDerivAt.comp (f:=fun x => (z.1,x)) z.2
    (HasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2) (hasFDerivAt_id _))
  change _ = fderiv ℝ (F ∘ (fun x => (z.1,x))) z.2 (axis k)
  rw [hh.fderiv]
  rfl

lemma del_second (h : SmoothAt F z) (d e : Axis) :
    del d (del e F) z = fderiv ℝ (fderiv ℝ F) z (direction d) (direction e) := by
  have h' := h.fderiv_right (m:=∞) (by simp)
  have hh := (h'.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (direction e) z)
  change fderiv ℝ (fun y => fderiv ℝ F y (direction e)) z (direction d) = _
  rw [hh.fderiv]
  simp

lemma del_comm (h : SmoothAt F z) (d e : Axis) : del d (del e F) z = del e (del d F) z := by
  rw [del_second h,del_second h]
  exact h.isSymmSndFDerivAt (by simp) _ _

variable {T R : ℝ} {p : Space}

lemma Regular.td_sd (h : Regular T p R F) (hz : z ∈ cyl T p R) (k : Index) :
    td (sd k F) z = sd k (td F) z := by
  rw [← del_time (h.space k z hz),← del_space (h.time z hz)]
  have he : sd k F =ᶠ[𝓝 z] del (some k) F := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact (del_space (h y hy) k).symm
  have ht : td F =ᶠ[𝓝 z] del none F := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact (del_time (h y hy)).symm
  rw [del_congr _ he,del_congr _ ht,del_comm (h _ hz)]

lemma Regular.sd_sd (h : Regular T p R F) (hz : z ∈ cyl T p R) (k j : Index) :
    sd k (sd j F) z = sd j (sd k F) z := by
  rw [← del_space (h.space j z hz),← del_space (h.space k z hz)]
  have he (k) : sd k F =ᶠ[𝓝 z] del (some k) F := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact (del_space (h y hy) k).symm
  rw [del_congr _ (he j),del_congr _ (he k),del_comm (h _ hz)]

lemma sd_congr (i : Index) (h : F =ᶠ[𝓝 z] G) : sd i F z = sd i G z := by
  have he : atTime F z.1 =ᶠ[𝓝 z.2] atTime G z.1 :=
    h.comp_tendsto (show Tendsto (fun x => (z.1,x)) (𝓝 z.2) (𝓝 z) from
      (continuous_const.prodMk continuous_id).continuousAt)
  unfold sd diff
  rw [he.fderiv_eq]

lemma sd_add (h : SmoothAt F z) (k : SmoothAt G z) (i : Index) :
    sd i (F+G) z = sd i F z + sd i G z := by
  have hh := ((smooth_space h).differentiableAt (by simp)).hasFDerivAt
  have hk := ((smooth_space k).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (atTime F z.1 + atTime G z.1) z.2 (axis i) = _
  rw [(hh.add hk).fderiv]
  rfl


end Wave
end Vacuum.Repair
