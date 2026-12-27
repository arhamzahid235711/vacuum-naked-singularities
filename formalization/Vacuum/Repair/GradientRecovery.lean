module

public import Vacuum.Repair.FrameDerivative

/-!
# Propagation of compatibility from one time slice in the moving frame
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι : Type} [Fintype ι] {z : Event} {Q : Equation ι}
    {D : Set Event} {Y : Column (Slot ι)}

namespace Equation

def Aligned (Q : Equation ι) (Y : Column (Slot ι)) (z : Event) : Prop :=
  ∀ k i, Q.recovered Y k i z = sd k (unknown Y i) z

structure Consistent (Q : Equation ι) (D : Set Event) (Y : Column (Slot ι)) : Prop
    extends Patch Q D Y where
  aligned : ∀ z ∈ D, Q.Aligned Y z

namespace Patch

variable (h : Q.Patch D Y)
include h

lemma horizontal (hz : z ∈ D) (i : ι) : td (unknown Y i) =ᶠ[𝓝 z] rateAt Y i :=
  (h.domain.eventually_mem hz).mono fun _ hy => h.time hy i

lemma slope_ode (hz : z ∈ D) (k : Index) (i : ι) :
    HasDerivAt (fun t => Q.recovered Y k i (t,z.2) - sd k (unknown Y i) (t,z.2)) 0 z.1 := by
  have hs : ∀ᶠ y in 𝓝 z, SmoothAt (unknown Y i) y :=
    (h.domain.eventually_mem hz).mono fun y hy => h.smooth (i,qSlot) y hy
  apply ((has_td (h.slope_reg hz k i)).fun_sub
    (has_td (smooth_sd hs.self_of_nhds k))).congr_deriv
  rw [h.recovered_derivative hz,mixed hs,sd_congr k (h.horizontal hz i),sub_self]

lemma align (hz : z ∈ D) (hm : ∀ d i, move d Y i z =
    ∑ k, Q.frame Y d k z * sd k (unknown Y i) z) : Q.Aligned Y z := by
  intro k i
  have hg : Tri.Good (Q.C (record (unknown Y) z)) := (h.valid z hz).1.2.good
  change ∑ d, Q.R k d (record (unknown Y) z) * move d Y i z = _
  simp_rw [hm]
  exact Tri.invert hg (fun j => sd j (unknown Y i) z) k

end Patch

theorem Patch.consistent {q : Event} {ℓ T : ℝ} (h : Q.Patch (interiorBox q ℓ T) Y)
    (hi : ∀ x, ‖x-q.2‖ < 2*ℓ → Q.Aligned Y (q.1,x)) :
    Q.Consistent (interiorBox q ℓ T) Y := by
  refine ⟨h,fun z hz k i => ?_⟩
  let f (t : ℝ) := Q.recovered Y k i (t,z.2) - sd k (unknown Y i) (t,z.2)
  have hd (s) (hs : s ∈ ball q.1 (T*ℓ)) : HasDerivAt f 0 s :=
    h.slope_ode (z:=(s,z.2)) ⟨by simpa only [mem_ball,Real.dist_eq] using hs,hz.2⟩ k i
  have ht := (abs_nonneg _).trans_lt hz.1
  have h₀ := mem_ball_self ht (x:=q.1)
  have h₁ : z.1 ∈ ball q.1 (T*ℓ) := by rw [mem_ball,Real.dist_eq]; exact hz.1
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ..).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) h₁ h₀
  exact sub_eq_zero.mp (he.trans (sub_eq_zero.mpr (hi z.2 hz.2 k i)))

namespace Consistent

variable (h : Q.Consistent D Y)
include h

lemma true_move (hz : z ∈ D) (d : Index) (i : ι) :
    move d Y i z = ∑ k, Q.frame Y d k z * sd k (unknown Y i) z := by
  rw [h.restored hz]
  simp_rw [h.aligned z hz _ i]

lemma gradient_read (hz : z ∈ D) :
    Q.slope (record Y z) = gradient (unknown Y) z := by
  funext k i
  cases k with
  | none => exact (h.time hz i).symm
  | some k => exact h.aligned z hz k i

lemma jet_read (hz : z ∈ D) :
    Q.jetAt (record Y z) = (z,arguments (unknown Y) z) := by
  rw [jetAt,h.gradient_read hz]
  rfl

lemma frame_space (hz : z ∈ D) (d j k : Index) :
    sd k (Q.frame Y d j) z = Q.vary d j (some k) (record Y z) := by
  have hs (i) : SmoothAt (unknown Y i) z := h.smooth (i,qSlot) z hz
  have hh := del_chain hs (f:=Q.L d j) ((h.valid z hz).1.2.frame_reg d j) (some k)
  rw [← h.gradient_read hz] at hh
  exact (del_space (h.frame_reg hz d j) k).symm.trans hh

end Consistent
end Equation
end LocalWave
end Vacuum.Repair
