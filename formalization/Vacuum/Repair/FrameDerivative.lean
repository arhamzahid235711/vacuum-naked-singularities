module

public import Vacuum.Repair.TimePatch

/-!
# Exact differentiation of a moving frame and the recovered gradients
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι : Type} [Fintype ι] {U : Column ι} {z : Event}

lemma smooth_record (h : ∀ i, SmoothAt (U i) z) : ContDiffAt ℝ ∞ (record U) z :=
  contDiffAt_id.prodMk (smooth_evaluate h)

lemma del_chain {f : Base ι → ℝ} (h : ∀ i, SmoothAt (U i) z)
    (hf : ContDiffAt ℝ ∞ f (record U z)) (a : Axis) :
    del a (f ∘ record U) z = fderiv ℝ f (record U z) (direction a,gradient U z a) := by
  have he : fderiv ℝ (evaluate U) z (direction a) = gradient U z a := by
    unfold evaluate
    rw [fderiv_pi (φ:=U) (fun i => (h i).differentiableAt (by simp))]
    funext i
    cases a with
    | none => exact del_time (h i)
    | some k => exact del_space (h i) k
  have hd := (hasFDerivAt_id (𝕜:=ℝ) z).prodMk
    ((smooth_evaluate h).differentiableAt (by simp)).hasFDerivAt
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.comp (f:=record U) z hd
  rw [del,hh.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,he]
  rfl

lemma mixed {F : Spacetime} (h : ∀ᶠ y in 𝓝 z, SmoothAt F y) (k : Index) :
    td (sd k F) z = sd k (td F) z := by
  have h₀ := h.self_of_nhds
  rw [← del_time (smooth_sd h₀ k),← del_space (smooth_td h₀)]
  have he : sd k F =ᶠ[𝓝 z] del (some k) F := h.mono fun _ hy => (del_space hy k).symm
  have ht : td F =ᶠ[𝓝 z] del none F := h.mono fun _ hy => (del_time hy).symm
  rw [del_congr _ he,del_congr _ ht,del_comm h₀]

variable {Q : Equation ι} {D : Set Event} {Y : Column (Slot ι)}

namespace Equation

def recovered (Q : Equation ι) (Y : Column (Slot ι)) (k : Index) (i : ι) : Spacetime :=
  fun y => Q.slope (record Y y) (some k) i

namespace Patch

variable (h : Q.Patch D Y)
include h

lemma pullback (hz : z ∈ D) : ContDiffAt ℝ ∞ (record Y) z :=
  smooth_record fun i => h.smooth i z hz

lemma frame_reg (hz : z ∈ D) (d k : Index) : SmoothAt (Q.frame Y d k) z :=
  ((h.valid z hz).1.left d k).comp z (h.pullback hz)

lemma slope_reg (hz : z ∈ D) (k : Index) (i : ι) : SmoothAt (Q.recovered Y k i) z :=
  (contDiffAt_pi.mp ((h.valid z hz).1.slope_reg (some k)) i).comp z (h.pullback hz)

lemma restored (hz : z ∈ D) (i : ι) (d : Index) :
    move d Y i z = ∑ k, Q.frame Y d k z * Q.recovered Y k i z :=
  (Tri.restore (h.valid z hz).1.2.good (fun j => move j Y i z) d).symm

lemma frame_time (hz : z ∈ D) (d j : Index) :
    td (Q.frame Y d j) z = Q.vary d j none (record Y z) := by
  have h₀ : gradient (unknown Y) z none = Q.slope (record Y z) none := funext (h.time hz)
  have hs (i) : SmoothAt (unknown Y i) z := h.smooth (i,qSlot) z hz
  have hh := del_chain hs (f:=Q.L d j) ((h.valid z hz).1.2.frame_reg d j) none
  rw [h₀] at hh
  exact (del_time (h.frame_reg hz d j)).symm.trans hh

lemma derivative_move (hz : z ∈ D) (i : ι) (d : Index) :
    td (move d Y i) z = (∑ k, Q.frame Y d k z * td (Q.recovered Y k i) z) +
      Q.lower d none i (record Y z) := by
  have he : move d Y i =ᶠ[𝓝 z] fun y => ∑ k, (Q.frame Y d k * Q.recovered Y k i) y :=
    (h.domain.eventually_mem hz).mono fun _ hy => h.restored hy i d
  rw [td_congr he,td_sum (fun k => Q.frame Y d k * Q.recovered Y k i)
    (fun k => (h.frame_reg hz d k).mul (h.slope_reg hz k i)),lower,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [td_mul (h.frame_reg hz d k) (h.slope_reg hz k i),h.frame_time hz,add_comm]
  rfl

lemma recovered_derivative (hz : z ∈ D) (k : Index) (i : ι) :
    td (Q.recovered Y k i) z = sd k (rateAt Y i) z := by
  have hf (d : Index) :
      (∑ j, Q.frame Y d j z * td (Q.recovered Y j i) z) =
        ∑ j, Q.frame Y d j z * sd j (rateAt Y i) z :=
    add_right_cancel <| (h.derivative_move hz i d).symm.trans
      ((h.solve z hz _).trans (Q.m_row Y z i d))
  have hg : Tri.Good (Q.C (record (unknown Y) z)) := (h.valid z hz).1.2.good
  exact (Tri.invert hg (fun j => td (Q.recovered Y j i) z) k).symm.trans
    ((Finset.sum_congr rfl fun d _ => congrArg (Q.R k d (record (unknown Y) z) * ·) (hf d)).trans
      (Tri.invert hg (fun j => sd j (rateAt Y i) z) k))

end Patch
end Equation
end LocalWave
end Vacuum.Repair
