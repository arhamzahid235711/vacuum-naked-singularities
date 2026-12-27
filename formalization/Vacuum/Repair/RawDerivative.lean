module

public import Vacuum.Repair.WaveRows

/-!
# Consistency of the reconstructed gradients by an exact differential identity
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R : ℝ} {p : Space} {z : Event}
    {H : Band Q r} {Y : Column (Node ι)}

namespace Development
variable (h : Solves H.law T p R Y)
include h

lemma scalar_pos (hz : z ∈ cyl T p R) (d : Beam) :
    0 < Q.scale d (evaluate (field Y) z) :=
  (H.valid _ (h.ball z hz)).speed_pos d

lemma scalar_reg (hz : z ∈ cyl T p R) (d : Beam) :
    ContDiffAt ℝ ∞ (Q.scale d) (evaluate (field Y) z) :=
  (H.valid _ (h.ball z hz)).smooth_scale d

lemma state_deriv (hz : z ∈ cyl T p R) :
    HasDerivAt (fun t => evaluate (field Y) (t,z.2)) (evaluate (rate Y) z) z.1 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (has_td (h.regular (i,fieldSlot) z hz)).congr_deriv (field_deriv h hz i)

lemma scale_deriv (hz : z ∈ cyl T p R) (d : Beam) :
    HasDerivAt (fun t => Q.scale d (evaluate (field Y) (t,z.2)))
      (Q.variation d (evaluate (field Y) z) (evaluate (rate Y) z)) z.1 :=
  ((scalar_reg h hz d).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f:=fun t => evaluate (field Y) (t,z.2)) z.1 (state_deriv h hz)

lemma raw_deriv (hz : z ∈ cyl T p R) (d : Beam) (i : ι) :
    HasDerivAt (fun t => Q.raw d (evaluate Y (t,z.2)) i)
      (along d (rate Y i) z) z.1 := by
  have hs := (scalar_pos h hz d).ne'
  have hw := (has_td (h.regular (i,beamSlot d) z hz)).congr_deriv (beam_deriv h hz i d)
  have hv := hw.fun_div (scale_deriv h hz d) hs
  have he (u : Event) : Q.raw d (evaluate Y u) i =
      rays d Y i u / Q.scale d (evaluate (field Y) u) :=
    (div_eq_inv_mul ..).symm
  simp_rw [he]
  apply hv.congr_deriv
  rw [he]
  change ((_ + _) * _ - rays d Y i z * _) / _ = _
  field_simp
  ring

lemma directional_deriv (hz : z ∈ cyl T p R) (d : Beam) (i : ι) :
    HasDerivAt (fun t => along d (field Y i) (t,z.2))
      (along d (rate Y i) z) z.1 := by
  have he : td (field Y i) =ᶠ[𝓝 z] rate Y i := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact field_deriv h hy i
  have hh (k) : HasDerivAt (fun t => sd k (field Y i) (t,z.2)) (sd k (rate Y i) z) z.1 :=
    (has_td ((h.regular (i,fieldSlot)).space k z hz)).congr_deriv
      (((h.regular (i,fieldSlot)).td_sd hz k).trans (sd_congr k he))
  exact HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k t => vector d k * sd k (field Y i) (t,z.2))
    (fun k _ => (hh k).const_mul (vector d k))

end Development

end Hyper
end Vacuum.Repair
