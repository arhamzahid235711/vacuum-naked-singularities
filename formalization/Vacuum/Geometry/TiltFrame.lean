module

public import Vacuum.Geometry.TiltSourceBound
public import Vacuum.Geometry.RayBudget

/-!
Qualitative regularity on the entire repaired piece, including
the front. It ensures that the coordinate integrals used in
the source budget really are finite. The conormal weight occurs
only in estimates on the complement of the front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter Complex
open scoped Topology

structure TiltFrame (n : ℕ) (f : Vec → ℝ) (z : Slopes) (x : Vec) : Prop where
  shift : ContDiffAt ℝ (↑(n+1:ℕ)) f x
  slope_reg : ContDiffAt ℝ n (slope z) x
  steady : ∀ᶠ y in 𝓝 x, Steady f z y

variable {M : Lorentz} {E : Tetrad} {x : Vec} {f : Vec → ℝ} {z : Slopes} {n : ℕ}

theorem angular_cont {F : Scalar} (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) :
    ContinuousAt (angularSum n F) x :=
  (sumSq_cont (du_reg hf 2)).add (sumSq_cont (du_reg hf 3))

theorem angular_incoming_cont (h : Reserve M E n x) : ContinuousAt (incomingAngular n M E) x :=
  (angular_cont (h.entry_regular .Bbar)).add (angular_cont (h.entry_regular .Bm))

theorem source_raw_reg (ho : OpticalAt M E x) (hr : Reserve M E n x) (hv : M.IsVacuum)
    {a : Slot} (ha : Normal a) : ContDiffAt ℝ n (rawSource M E a) x := by
  apply ((raw_regular (-1) 2 (shape_regular hr a).1).sub
    (raw_regular 1 0 (shape_regular hr a).2)).congr_of_eventuallyEq
  filter_upwards [ho.optical_near,region_open.eventually_mem hr.patch_mem.1] with y hy ht
  exact (sub_eq_iff_eq_add'.mpr (raw_identity hy hv ha ht)).symm

namespace TiltFrame

variable (h : TiltFrame n f z x)
include h

theorem positive : 0 < shifted f x := h.steady.self_of_nhds.positive

theorem lifted : ContDiffAt ℝ (↑(n+1:ℕ)) (liftReal f) x :=
  ofRealCLM.contDiff.contDiffAt.comp _ h.shift

theorem trace : ContDiffAt ℝ (↑(n+1:ℕ)) (tiltTrace f) x := by
  have hr : ContDiffAt ℝ (↑(n+1:ℕ)) radius x := by unfold radius; fun_prop
  exact ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.div (hr.sub h.shift) h.positive.ne')

theorem boost : ContDiffAt ℝ n (tiltBoost f z) x := by
  rw [tiltBoost_eq]
  exact h.slope_reg.neg.mul (h.trace.of_le (Nat.cast_le.mpr (Nat.le_succ _)))

theorem c_regular : ContDiffAt ℝ n (tiltC f z) x := by
  have hg : ContDiffAt ℝ n (slopeGrad f) x := (du_reg h.lifted 2).add
    (contDiffAt_const.mul (du_reg h.lifted 3))
  have hr := h.trace.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  apply (h.slope_reg.add ((raw_coeff 0 0 x n).1.mul (hr.mul hg))).congr_of_eventuallyEq
  exact h.steady.mono fun _ hy => tilt_c_eq hy.diff z

theorem continuous : ContinuousAt (tiltSize n f z) x :=
  ((sumSq_cont (h.lifted.of_le (Nat.cast_le.mpr (Nat.le_succ n)))).add
    (angular_cont h.lifted)).add (sumSq_cont h.slope_reg)

theorem delta_boost (ho : OpticalAt M E x) (hr : Reserve M E n x) :
    ContDiffAt ℝ n (deltaBoost M E f z) x := by
  have hh : ContDiffAt ℝ n (boostPair M E) x :=
    ((hr.entry_regular .BL).neg.of_le (Nat.cast_le.mpr (Nat.le_succ _))).congr_of_eventuallyEq
      (ho.optical_near.mono fun _ hy => boost_entry hy)
  exact hh.sub h.boost

theorem delta_drift (hr : Reserve M E n x) :
    ContDiffAt ℝ n (deltaCoord E f z 0) x := by
  have he (i : Slot) :=
    contDiffAt_pi.mp ((hr.tetrad i).of_le (Nat.cast_le.mpr (show n ≤ n+2 by omega))) 0
  exact (mk_regular (he 2) (he 3)).sub h.c_regular

theorem delta_scalar (ho : OpticalAt M E x) (hr : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (deltaTrace M E f) x := by
  have hu : ContDiffAt ℝ (↑(n+1:ℕ)) (incomingTrace M E) x :=
    (shape_regular hr 0).2.congr_of_eventuallyEq
      (ho.optical_near.mono fun _ hy => hy.scalarN_eq.symm)
  exact hu.sub h.trace

theorem linear_cont (ho : OpticalAt M E x) (hr : Reserve M E n x) :
    ContinuousAt (linearSize n M E f z) x :=
  (sumSq_cont (h.delta_boost ho hr)).add (sumSq_cont (h.delta_drift hr))

theorem source_cont (ho : OpticalAt M E x) (hr : Reserve M E n x) (hv : M.IsVacuum) :
    ContinuousAt (sumSq n (deltaSource M E f)) x :=
  sumSq_cont ((source_raw_reg ho hr hv (a:=0) (.inl rfl)).add (raw_regular 1 0 h.trace))

end TiltFrame
end Vacuum.Geometry.Spin.Spherical.Round
