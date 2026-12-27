module

public import Vacuum.Geometry.MetricScale
public import Vacuum.Geometry.FrontPieceGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Intrinsic transition across compared physical scales. From the
metric and normalized frame on a chart germ derive the exact
weights of the connection, gradient, and curvature. The source
chart uses the larger length unit. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter Complex ContinuousLinearMap
open scoped Topology

structure ScaleMatch (c : ℝ) (M N : Lorentz) (E F : Tetrad)
    (Φ : Vec → Vec) (x : Vec) : Prop where
  positive : 0 < c
  isometry : (M.scaleBy c positive.ne').IsometryAt N Φ x
  frame : ∀ᶠ y in 𝓝 x, ∀ i, D (E i y) Φ y = c • F i (Φ y)

namespace ScaleMatch

variable {c : ℝ} {M N : Lorentz} {E F : Tetrad} {Φ : Vec → Vec} {x : Vec}
    (h : ScaleMatch c M N E F Φ x)
include h

theorem germ : ∀ᶠ y in 𝓝 x, ScaleMatch c M N E F Φ y := by
  filter_upwards [h.isometry.germ,eventually_eventually_nhds.mpr h.frame] with y hy hh
  exact ⟨h.positive,hy,hh⟩

theorem rotation (he : FrameAt M E x) (hf : FrameAt N F (Φ x)) (i j k : Slot) :
    rot M E i j k x = c * rot N F i j k (Φ x) := by
  have ht : (fun y => c • F j y) ∘ Φ =ᶠ[𝓝 x] Lorentz.push Φ (E j) :=
    h.frame.mono fun _ hy => (hy j).symm
  have ha := h.isometry.push_pair (Y:=fun y => c • F j y) (E i x) (E k x) (he.diff j)
    ((hf.diff j).const_smul c) ht
  rw [M.scaled_pair,M.scaled_cov _ he.here.inside,h.frame.self_of_nhds i,
    h.frame.self_of_nhds k,N.cov_smul (differentiableAt_const c) (hf.diff _),D_const,
    zero_smul,add_zero] at ha
  have hh (u : Vec) :
      N.cov id (c • u) (F j) (Φ x) = c • N.cov id u (F j) (Φ x) := by
    simp [Lorentz.cov,D,smul_add]
  rw [hh] at ha
  simp only [map_smul,smul_apply,smul_eq_mul] at ha
  apply mul_left_cancel₀ (pow_ne_zero 2 h.positive.ne')
  change c^2 * M.g x (M.cov id (E i x) (E j) x) (E k x) =
    c^2 * (c * N.g (Φ x) (N.cov id (F i (Φ x)) (F j) (Φ x)) (F k (Φ x)))
  rw [← ha]
  ring

theorem curvature (hs : ContDiffAt ℝ 3 Φ x) (i j k l : Slot) :
    components M E x i j k l = c^2 * components N F (Φ x) i j k l := by
  have ha := h.isometry.lowered_curvature hs (E i x) (E j x) (E k x) (E l x)
  rw [M.scaled_rm _ h.isometry.domain] at ha
  simp only [h.frame.self_of_nhds,Lorentz.rm,N.R_smul_left,N.R_smul_mid,N.R_smul_right,
    map_smul,smul_apply,smul_eq_mul] at ha
  apply mul_left_cancel₀ (pow_ne_zero 2 h.positive.ne')
  unfold components Lorentz.rm
  rw [← ha]
  ring

theorem weyl (hs : ContDiffAt ℝ 3 Φ x) (i : Fin 5) :
    W M E x i = (↑c:ℂ)^2 * W N F (Φ x) i := by
  fin_cases i <;> apply Complex.ext <;>
    simp [W,read,blade,h.curvature hs,sq,mul_re,mul_im] <;> ring

theorem theta (he : FrameAt M E x) (hf : FrameAt N F (Φ x)) :
    trL M E x = c * trL N F (Φ x) := by
  rw [trL,trL,h.rotation he hf,h.rotation he hf,mul_add]

theorem boost_scale (he : FrameAt M E x) (hf : FrameAt N F (Φ x)) (i : Slot) :
    boost M E i x = c * boost N F i (Φ x) := by
  rw [boost,boost,h.rotation he hf]
  ring

theorem compensated_scale (he : FrameTwo M E x) (hf : FrameTwo N F (Φ x)) (i : Slot) :
    compensated M E i x = c^2 * compensated N F i (Φ x) := by
  have ht : trL M E =ᶠ[𝓝 x] fun y => c * (trL N F ∘ Φ) y := by
    filter_upwards [h.germ,he.frame_near,h.isometry.diff.continuousAt.eventually hf.frame_near]
      with y hy hh hh'
    exact hy.theta hh hh'
  rw [compensated,compensated,D_congr ht,
    D_product (differentiableAt_const c) (hf.trace_diff.comp x h.isometry.diff),D_const,
    D_comp _ hf.trace_diff h.isometry.diff,h.frame.self_of_nhds i,
    h.boost_scale he.toFrameAt hf.toFrameAt,h.theta he.toFrameAt hf.toFrameAt]
  simp only [D,map_smul,smul_eq_mul]
  ring

end ScaleMatch
end Vacuum.Geometry.Spin
