module

public import Vacuum.Cap.ScaleJets

/-!
The affine gauge passes from a neighboring normalized shell by the
actual pullback of the connection. The incoming coordinate covector
scales with the same factor as the incoming frame vector.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Units

open Geometry Spin Spherical Round Calc Front Filter Set
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {c : ℝ} {x : Vec}
    (h : ScaleMatch c M N E F (dilate c) x)
include h

theorem derivative (i : Slot) (hd : DifferentiableAt ℝ (F i) (dilate c x)) :
    DifferentiableAt ℝ (E i) x := by
  have hr := (dilate c⁻¹).differentiableAt.comp x ((hd.comp x
    (dilate c).differentiableAt).const_smul c)
  exact hr.congr_of_eventuallyEq (h.germ.mono fun _ hy => frame_recover hy i)

theorem normalized (hn : NullAt N F (dilate c x)) : NullAt M E x := by
  apply null_of_gram (show x ∈ M.domain from h.isometry.domain)
  intro i l
  have hu := h.isometry.pairing (E i x) (E l x)
  rw [M.scaled_pair,h.frame.self_of_nhds i,h.frame.self_of_nhds l] at hu
  simp only [map_smul,smul_apply,smul_eq_mul,hn.gram] at hu
  apply mul_left_cancel₀ (pow_ne_zero 2 h.positive.ne')
  rw [← hu,sq,mul_assoc]

theorem gauge (hf : PointGauge N F (dilate c x)) (hr : FrameAt N F (dilate c x)) :
    PointGauge M E x := by
  have hn := normalized h hf.null
  refine ⟨hn,?_,?_,?_⟩
  · apply h.isometry.injective
    change D _ _ _ = D _ _ _
    rw [h.frame.self_of_nhds 0,hf.incoming,directional]
    simp [rate]
  · intro a
    have hu := h.isometry.pairing (E 0 x) a
    rw [M.scaled_pair,h.frame.self_of_nhds 0] at hu
    simp only [map_smul,smul_apply,smul_eq_mul,hf.dual,D,ContinuousLinearMap.fderiv,each] at hu
    apply mul_left_cancel₀ (pow_ne_zero 2 h.positive.ne')
    rw [← hu]
    simp [rate]
    ring
  intro i
  apply M.g_ext hn.inside
  intro a
  have ht : (fun y => c • F i y) ∘ dilate c =ᶠ[𝓝 x] Lorentz.push (dilate c) (E i) :=
    h.frame.mono fun _ hy => (hy i).symm
  have ha := h.isometry.push_pair (Y:=fun y => c • F i y) (E 0 x) a
    (derivative h _ (hr.diff _)) ((hr.diff i).const_smul c) ht
  rw [M.scaled_pair,M.scaled_cov _ hn.inside,h.frame.self_of_nhds 0,
    N.cov_smul (differentiableAt_const c) (hr.diff _),D_const,zero_smul,add_zero] at ha
  have hh : N.cov id (c • F 0 (dilate c x)) (F i) (dilate c x) =
      c • N.cov id (F 0 (dilate c x)) (F i) (dilate c x) := by
    simp [Lorentz.cov,D,smul_add]
  rw [hh,hf.parallel,smul_zero,smul_zero,map_zero] at ha
  rw [map_zero]
  exact (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero 2 h.positive.ne')

end Vacuum.Cap.Units
