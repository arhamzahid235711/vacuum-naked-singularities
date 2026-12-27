module

public import Vacuum.Global.FrontInterior

/-!
# Tangential coordinate data for the curvature test

The derivative of the shear square is recovered from its tangential
jet on the face. Thus no derivative in the singular direction is
needed at the front. This version uses the unit cut and the clock
orientation L(v)=1 of the reversed signed chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry Geometry.Spin

abbrev FaceCoords := ℝ × (Fin 2 → ℝ)

theorem SmoothFront.regular (F : SmoothFront) :
    DifferentiableAt ℝ (shearSquare F.metric F.frame) F.point := by
  have h := F.adapted
  have ha := (h.rot_diff 2 1 2).fun_sub (h.rot_diff 3 1 3)
  have hb := (h.rot_diff 2 1 3).fun_add (h.rot_diff 3 1 2)
  unfold shearSquare
  simp only [pow_two]
  exact (div_diff (ha.fun_mul ha) 2).fun_add (div_diff (hb.fun_mul hb) 2)

/-- A common affine three-plane at the front. The scalar shear
denotes the squared norm of the trace-free part of l. The two numbers
D and P enter through the limiting measured trace and nonaffinity. -/
structure FaceJet {ι W : Type*} (l : Filter ι) (F : ι → SmoothFront)
    (K : Set W) (q : W → ℝ) (ω : W) (D P : ℝ) where
  face : FaceCoords →L[ℝ] Vec
  z : FaceCoords
  unit : z.1 = 1
  location : ∀ i, face z = (F i).point
  vel : ι → FaceCoords
  tangent : ∀ i, face (vel i) = (F i).frame 1 (F i).point
  u : FaceCoords
  clock : u.1 = 1
  velocity : Tendsto vel l (𝓝 u)
  shear : FaceCoords → ℝ
  smooth : DifferentiableAt ℝ shear z
  angle : FaceCoords → W
  label : angle z = ω
  homogeneous : ∀ᶠ y in 𝓝 z, angle y ∈ K ∧ y.1^2 * shear y = q (angle y)
  values : Tendsto (fun i => (F i).S) l (𝓝 (shear z))
  first : Tendsto
    (fun i => fderiv ℝ (shearSquare (F i).metric (F i).frame ∘ face) z)
      l (𝓝 (fderiv ℝ shear z))
  expansion : Tendsto (fun i => trL (F i).metric (F i).frame (F i).point) l (𝓝 (2-D))
  lapse : Tendsto (fun i => kappa (F i).metric (F i).frame (F i).point) l (𝓝 (4*P))

namespace FaceJet
variable {ι W : Type*} {l : Filter ι} {F : ι → SmoothFront}
    {K : Set W} {q : W → ℝ} {ω : W} {D P : ℝ} (H : FaceJet l F K q ω D P)

theorem tangent_entry (i : ι) :
    fderiv ℝ (shearSquare (F i).metric (F i).frame ∘ H.face) H.z (H.vel i) =
      (F i).dS := by
  have hc : DifferentiableAt ℝ (shearSquare (F i).metric (F i).frame) (H.face H.z) := by
    rw [H.location]
    exact (F i).regular
  rw [fderiv_comp H.z hc H.face.differentiableAt,H.face.fderiv]
  change fderiv ℝ (shearSquare (F i).metric (F i).frame) (H.face H.z) (H.face (H.vel i)) = _
  rw [H.location,H.tangent]
  rfl

theorem derivative_limit : Tendsto (fun i => (F i).dS) l (𝓝 (fderiv ℝ H.shear H.z H.u)) := by
  have hc : Continuous (fun p : (FaceCoords →L[ℝ] ℝ) × FaceCoords => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.continuousAt.tendsto.comp (H.first.prodMk_nhds H.velocity)).congr'
    (Eventually.of_forall H.tangent_entry)

def line (t : ℝ) : FaceCoords := H.z + t • H.u

theorem line_zero : H.line 0 = H.z := by simp [line]

theorem line_time (t : ℝ) : (H.line t).1 = 1+t := by
  simp [line,H.unit,H.clock]

theorem line_deriv : HasDerivAt H.line H.u 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const H.u).const_add H.z
  rw [one_smul] at hd
  exact hd

/-- Extract the scalar law in the direction of L at the base point.
A straight line through the face suffices for this directional test. -/
def trace : FrontLimit l F K q ω where
  scale := fun t => 1 + t
  shear := H.shear ∘ H.line
  angular := H.angle ∘ H.line
  speed := 1
  slope := fderiv ℝ H.shear H.z H.u
  coeff := 4*P - (2-D)
  pos := by norm_num
  dr := (hasDerivAt_id' _).const_add 1
  ds := by
    have h : HasFDerivAt H.shear (fderiv ℝ H.shear H.z) (H.line 0) := by
      rw [H.line_zero]
      exact H.smooth.hasFDerivAt
    exact h.comp_hasDerivAt (f := H.line) 0 H.line_deriv
  start := by simp only [Function.comp_apply,H.line_zero,H.label]
  profile := by
    have h : Tendsto H.line (𝓝 0) (𝓝 H.z) := by
      simpa only [H.line_zero] using H.line_deriv.continuousAt.tendsto
    filter_upwards [h.eventually H.homogeneous] with t ht
    rw [H.line_time] at ht
    exact ht
  values := by simpa only [Function.comp_apply,H.line_zero] using H.values
  derivatives := H.derivative_limit
  coefficients := H.lapse.sub H.expansion

theorem gap (h : D + 4*P < 1) : H.trace.gap ≠ 0 := by
  change (1:ℝ) + (1+0) * (4*P - (2-D)) ≠ 0
  linarith only [h]

end FaceJet
end Vacuum.Global
