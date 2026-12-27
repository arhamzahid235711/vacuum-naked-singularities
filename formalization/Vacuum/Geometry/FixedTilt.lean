module

public import Vacuum.Geometry.FrameCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moving shift and tilt are constant on the *actual* incoming
lines. This property propagates to the squared high measurements
including an angular derivative of the shift. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open MeasureTheory Calc Filter Set Complex
open scoped Topology

namespace Calc

variable {n : ℕ} {I : List Slot} {f : Scalar} {x : Vec}

theorem steady_du (hf : ContDiffAt ℝ 2 f x)
    (hh : normal f =ᶠ[𝓝 x] fun _ => 0) (i : Slot) : normal (du i f) x = 0 := by
  rw [normal_du hf,du,D_congr hh,D_const,hh.self_of_nhds]
  simp

theorem steady_word (hf : ContDiffAt ℝ (↑(n+1:ℕ)) f x) (hi : I.length ≤ n)
    (hh : normal f =ᶠ[𝓝 x] fun _ => 0) :
    normal (iter I f) x = 0 := by
  induction I generalizing x with
  | nil => exact hh.self_of_nhds
  | cons i I ih =>
    have ht := iter_reg I hf (n:=2) (by simp only [List.length_cons] at hi; omega)
    apply steady_du (by simpa using ht)
    filter_upwards [hf.eventually (Inputs.finite _),eventually_eventually_nhds.mpr hh] with y hy hy'
    exact ih hy (by simp at hi; omega) hy'

theorem SignedRay.steady {r : SignedRay} {R t u : ℝ} (h : r.smooth n R f)
    (hh : ∀ s ∈ Icc 0 R, normal f =ᶠ[𝓝 (r.point s)] fun _ => 0)
    (ht : t ∈ Icc 0 R) (hu : u ∈ Icc 0 R) :
    sumSq n f (r.point t) = sumSq n f (r.point u) := by
  apply Finset.sum_congr rfl
  intro I hI
  have hi := (mem_bundle n I).mp hI
  have hd (v : ℝ) (hv : v ∈ Icc 0 R) :
      HasDerivAt (iter I f ∘ r.point) 0 v := by
    have he := r.derive (iter_diff I (h v hv) (by omega))
    rw [source,steady_word (h v hv) hi (hh v hv),smul_zero] at he
    exact he
  have he := (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (hd v hv).differentiableAt)
    (C:=0) (fun v hv => by rw [(hd v hv).deriv,norm_zero]) hu ht
  rw [zero_mul] at he
  exact congrArg normSq (sub_eq_zero.mp (norm_eq_zero.mp (he.antisymm (norm_nonneg _))))

end Calc

namespace Round

variable {n : ℕ} {x : Vec} {f : Vec → ℝ} {z : Slopes}

theorem TiltFrame.lifted_fixed (h : TiltFrame n f z x) :
    normal (liftReal f) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.steady] with y hy
  exact (D_ofReal hy.diff (axis 0)).trans (by rw [hy.fixed.self_of_nhds,ofReal_zero])

theorem TiltFrame.angular_fixed (h : TiltFrame (n+1) f z x) (i : Slot) :
    normal (du i (liftReal f)) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.lifted.eventually (Inputs.finite _),
    eventually_eventually_nhds.mpr h.lifted_fixed] with y hy hy'
  exact steady_du (hy.of_le (by exact_mod_cast show 2 ≤ n+1+1 by omega)) hy' _

theorem steady_size {r : SignedRay} {R t u : ℝ}
    (h : ∀ v ∈ Icc 0 R, TiltFrame (n+1) f z (r.point v))
    (ht : t ∈ Icc 0 R) (hu : u ∈ Icc 0 R) :
    tiltSize n f z (r.point t) = tiltSize n f z (r.point u) := by
  have hf : r.smooth n R (liftReal f) := fun _ hv =>
    (h _ hv).lifted.of_le (Nat.cast_le.mpr (Nat.le_succ _))
  have hz : r.smooth n R (slope z) := fun _ hv => (h _ hv).slope_reg
  have ha (i : Slot) : r.smooth n R (du i (liftReal f)) := fun _ hv => du_reg (h _ hv).lifted i
  have he (i : Slot) := SignedRay.steady (ha i) (fun _ hv => (h _ hv).angular_fixed i) ht hu
  rw [tiltSize,tiltSize,angularSum,angularSum,he 2,he 3,
    SignedRay.steady hf (fun _ hv => (h _ hv).lifted_fixed) ht hu,
    SignedRay.steady hz (fun _ hv => (h _ hv).steady.mono fun _ hy => hy.N_slope) ht hu]

end Round

end Vacuum.Geometry.Spin.Spherical
