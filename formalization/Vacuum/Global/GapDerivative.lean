module

public import Vacuum.Global.GapBundle

/-!
# Curvature derivative in the time-transport gauge

The directional derivative is the principal (vacuum Bianchi) term,
plus terms linear in the derivative gap, the connection gap, and the
curvature gap. All signs refer to the curvature convention of Lorentz.rm.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

def movingGap (M N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4)
    (A B C Z : Vec → Vec) (x : Vec) : ℝ :=
  tensorGap M N Φ J x (A x) (B x) (C x) (Z x)

def lower (M N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4)
    (A B C Z : Vec → Vec) (x v : Vec) : ℝ :=
  N.g (Φ x) (N.nablaR (Φ x) (firstGap Φ J v x) (J x (A x)) (J x (B x))
    (J x (Z x))) (J x (C x)) +
  N.rm (Φ x) (secondGap M N Φ J v (A x) x) (J x (B x)) (J x (C x)) (J x (Z x)) +
  N.rm (Φ x) (J x (A x)) (secondGap M N Φ J v (B x) x) (J x (C x)) (J x (Z x)) +
  N.rm (Φ x) (J x (A x)) (J x (B x)) (secondGap M N Φ J v (C x) x) (J x (Z x)) +
  N.rm (Φ x) (J x (A x)) (J x (B x)) (J x (C x)) (secondGap M N Φ J v (Z x) x) +
  tensorGap M N Φ J x (M.cov id v A x) (B x) (C x) (Z x) +
  tensorGap M N Φ J x (A x) (M.cov id v B x) (C x) (Z x) +
  tensorGap M N Φ J x (A x) (B x) (M.cov id v C x) (Z x) +
  tensorGap M N Φ J x (A x) (B x) (C x) (M.cov id v Z x)

variable {M N : Lorentz} {Φ : Vec → Vec} {J : Vec → Matrix4} {U x : Vec}
  {A B C Z : Vec → Vec}

theorem nablaR_first (N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4) (x v a b d : Vec) :
    N.nablaR (Φ x) (D v Φ x) a b d =
      N.nablaR (Φ x) (J x v) a b d +
      N.nablaR (Φ x) (firstGap Φ J v x) a b d := by
  have h := (drEnd N (Φ x) a b d).map_add (J x v) (firstGap Φ J v x)
  rw [firstGap,add_sub_cancel] at h
  exact h

set_option maxHeartbeats 500000 in
theorem Gauge.moving (h : Gauge M N Φ J U x) (hA : ContDiffAt ℝ 1 A x)
    (hB : ContDiffAt ℝ 1 B x) (hC : ContDiffAt ℝ 1 C x) (hZ : ContDiffAt ℝ 1 Z x) :
    ContDiffAt ℝ 1 (movingGap M N Φ J A B C Z) x ∧
    ∀ v, D v (movingGap M N Φ J A B C Z) x =
      principal M N Φ J x v (A x) (B x) (C x) (Z x) + lower M N Φ J A B C Z x v := by
  have hJ : ContDiffAt ℝ 1 J x := h.vel.of_le (by norm_num)
  have hΦ : ContDiffAt ℝ 1 Φ x := h.pos.of_le (by norm_num)
  have hm := c1_slots (X := id) h.src h.srcReg contDiffAt_id hA hB hC hZ
  have hn := c1_slots h.tgt h.tgtReg hΦ (hJ.clm_apply hA) (hJ.clm_apply hB)
    (hJ.clm_apply hC) (hJ.clm_apply hZ)
  refine ⟨hn.1.sub hm.1,fun v => ?_⟩
  have e := D_sub v (hn.1.differentiableAt one_ne_zero) (hm.1.differentiableAt one_ne_zero)
  rw [hn.2 v,hm.2 v,nablaR_first,h.cov_J (hA.differentiableAt one_ne_zero),
    h.cov_J (hB.differentiableAt one_ne_zero),h.cov_J (hC.differentiableAt one_ne_zero),
    h.cov_J (hZ.differentiableAt one_ne_zero),D_id] at e
  refine e.trans ?_
  simp only [principal,lower,tensorGap,id_eq,Lorentz.rm,
    N.R_add_left,N.R_add_mid,N.R_add_right,map_add,add_apply]
  abel

end Vacuum.Global.Restart
