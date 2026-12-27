module

public import Vacuum.Geometry.TiltLaws
import Mathlib.Tactic.Ring

/-!
Commutation of the true angular derivatives in the trace
integral. The normal derivative and the integrating factor both
commute with the horizontal coordinate derivatives. Only ordinary
derivatives of the geometry occur in the angular source.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {x : Vec}
   {n : ℕ} {i : Slot} {F : Scalar}

theorem horizontal_radial (hi : Horizontal i) (x : Vec) :
    du i radialOne x = 0 := by
  have hd : du i radialOne x = ↑(D (conormal i x) radius x) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x (radius_diff x).hasFDerivAt).fderiv _
  rw [hd,D_radius]
  rcases hi with rfl|rfl <;> simp [conormal]

theorem radial_horizontal (hi : Horizontal i) (hf : DifferentiableAt ℝ F x) :
    du i (fun y => radialTwo y * F y) x = radialTwo x * du i F x := by
  have hd : D (conormal i x) radialOne x = 0 := horizontal_radial hi _
  unfold du radialTwo
  rw [D_product ((radial_diff _).fun_mul (radial_diff _)) hf,
    D_product (radial_diff _) (radial_diff _),hd]
  ring

theorem horizontal_normal (hi : Horizontal i) (hf : ContDiffAt ℝ 2 F x) :
    normal (fun y => radialTwo y * du i F y) x =
      du i (normal (fun y => radialTwo y * F y)) x := by
  have he : (fun y => radialTwo y * du i F y) =ᶠ[𝓝 x] du i (fun y => radialTwo y * F y) :=
    (hf.eventually (by simp)).mono fun _ hy => (radial_horizontal hi
      (hy.differentiableAt (by simp))).symm
  have hr : ContDiffAt ℝ 2 radialOne x :=
    ofRealCLM.contDiff.contDiffAt.comp _
      ((coord 1).contDiff.contDiffAt.sub (coord 0).contDiff.contDiffAt)
  have hn : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  rw [normal,D_congr he]
  exact (normal_du ((hr.mul hr).mul hf) i).trans (by simp [hn,radialTwo])

theorem trace_force_diff (ho : OpticalAt M E x) (hx : x ∈ Calc.patch) (hs : Steady f z x) :
    DifferentiableAt ℝ (traceForce M E f) x := by
  have hg : DifferentiableAt ℝ (tiltGap f) x :=
    (gap_regular (n:=1) (hs.regular.of_le (by simp)) hx hs.positive).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (connectionField M E .Bbar) x :=
    (trace_diff ho (polar_steady hx.1)).congr_of_eventuallyEq (polar_delta ho).symm
  exact (hg.fun_mul hg).fun_sub ((hb.fun_mul hb).fun_add
    (ho.Bm_diff.fun_mul (cnj_diff ho.Bm_diff)))

theorem trace_angular_germ (h : ClassicalAt M E n x) (hs : ∀ᶠ y in 𝓝 x, Steady f z y)
    (hd : ContDiffAt ℝ 2 (deltaTrace M E f) x) (hi : Horizontal i) :
    normal (fun y => radialTwo y * du i (deltaTrace M E f) y) =ᶠ[𝓝 x]
      fun y => radialTwo y * du i (traceForce M E f) y := by
  filter_upwards [hd.eventually (by simp),eventually_eventually_nhds.mpr (trace_germ h hs),
    h.optical.optical_near,Calc.patch_open.eventually_mem h.inside,hs] with y hy he ho hx ht
  rw [horizontal_normal hi hy,du,D_congr he]
  exact radial_horizontal hi (trace_force_diff ho hx ht)

end Vacuum.Geometry.Spin.Spherical.Round
