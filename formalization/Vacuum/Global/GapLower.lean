module

public import Vacuum.Global.GapCoefficients

/-!
# All lower order terms in the curvature equations

Each term is controlled by the square root of the sum of squared
coordinate errors and squared frame curvature errors.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {p : Vec} {A : Vec → Vec} {R : Vec → ℝ}

theorem applySlotsO {T : Vec → Covec} (ht : ∀ v, ContinuousAt (fun x => T x v) p)
    (ha : A =O[𝓝 p] R) : (fun y => T y (A y)) =O[𝓝 p] R := by
  have hb (i) := coeffO (ht (axis i)) (isBigO_pi.mp ha i)
  apply (sumO hb).congr_left
  intro y
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg (T y) (vec_expand (A y))

theorem cov_cont {M : Lorentz} {v : Vec → Vec} (hx : p ∈ M.domain)
    (ha : ContDiffAt ℝ 1 A p) (hv : ContinuousAt v p) :
    ContinuousAt (fun y => M.cov id (v y) A y) p := by
  have hd := D_cont (X := id) ha continuousAt_id hv
  have hg := ((M.Γ_diff hx).continuousAt.clm_apply hv).clm_apply ha.continuousAt
  simp only [Lorentz.cov,D_id,id_eq]
  exact hd.add hg

namespace Comparison.Local
variable {C : Comparison} (h : C.Local p)
include h

theorem image_reg (i : Fin 4) : ContDiffAt ℝ 1 (fun x => C.J x (C.e i x)) p :=
  (h.here.vel.of_le (by norm_num)).clm_apply (h.reg i)

theorem φreg : ContDiffAt ℝ 1 C.Φ p := h.here.pos.of_le (by norm_num)

theorem cov_reg (v i : Fin 4) :
    ContinuousAt (fun x => C.M.cov id (C.e v x) (C.e i) x) p :=
  cov_cont h.here.src (h.reg i) (h.cont v)

theorem drO (v a b c d : Fin 4) :
    (fun x => C.N.g (C.Φ x)
      (C.N.nablaR (C.Φ x) (C.A (C.e v x) x) (C.J x (C.e a x)) (C.J x (C.e b x))
        (C.J x (C.e d x))) (C.J x (C.e c x))) =O[𝓝 p] C.R := by
  apply applySlotsO (T := fun x =>
    ((C.N.g (C.Φ x)).flip (C.J x (C.e c x))).comp
      (drEnd C.N (C.Φ x) (C.J x (C.e a x)) (C.J x (C.e b x))
        (C.J x (C.e d x))).toContinuousLinearMap) _ (C.AO (h.cont v))
  intro w
  have hr := nablaR_cont h.here.tgt h.here.tgtReg w h.φreg
    (h.image_reg a) (h.image_reg b) (h.image_reg d)
  exact ((h.here.tgtReg.continuousAt.comp h.φreg.continuousAt).clm_apply hr).clm_apply
    (h.image_reg c).continuousAt

theorem lowerO (v a b c d : Fin 4) :
    (fun x => lower C.M C.N C.Φ C.J (C.e a) (C.e b) (C.e c) (C.e d)
      x (C.e v x)) =O[𝓝 p] C.R := by
  let Y (i : Fin 4) (x : Vec) := C.J x (C.e i x)
  have hc (i) (w : Vec) := c1_slots h.here.tgt h.here.tgtReg h.φreg
    (h.image_reg i) (h.image_reg b) (h.image_reg c) (contDiffAt_const (c := w))
  have h₁ := applySlotsO (T := fun x => rm₁ C.N (C.Φ x) (Y b x) (Y c x) (Y d x))
    (fun w => (c1_slots h.here.tgt h.here.tgtReg h.φreg (contDiffAt_const (c := w))
      (h.image_reg b) (h.image_reg c) (h.image_reg d)).1.continuousAt)
    (C.KO (h.cont v) (h.cont a))
  have h₂ := applySlotsO (T := fun x => rm₂ C.N (C.Φ x) (Y a x) (Y c x) (Y d x))
    (fun w => (c1_slots h.here.tgt h.here.tgtReg h.φreg (h.image_reg a)
      (contDiffAt_const (c := w)) (h.image_reg c) (h.image_reg d)).1.continuousAt)
    (C.KO (h.cont v) (h.cont b))
  have h₃ := applySlotsO (T := fun x => rm₃ C.N (C.Φ x) (Y a x) (Y b x) (Y d x))
    (fun w => (c1_slots h.here.tgt h.here.tgtReg h.φreg (h.image_reg a)
      (h.image_reg b) (contDiffAt_const (c := w)) (h.image_reg d)).1.continuousAt)
    (C.KO (h.cont v) (h.cont c))
  have h₄ := applySlotsO (T := fun x => rm₄ C.N (C.Φ x) (Y a x) (Y b x) (Y c x))
    (fun w => (hc a w).1.continuousAt) (C.KO (h.cont v) (h.cont d))
  have h₅ := h.QO (h.cov_reg v a) (h.cont b) (h.cont c) (h.cont d)
  have h₆ := h.QO (h.cont a) (h.cov_reg v b) (h.cont c) (h.cont d)
  have h₇ := h.QO (h.cont a) (h.cont b) (h.cov_reg v c) (h.cont d)
  have h₈ := h.QO (h.cont a) (h.cont b) (h.cont c) (h.cov_reg v d)
  exact ((((((((h.drO v a b c d).add h₁).add h₂).add h₃).add h₄).add h₅).add h₆).add h₇).add h₈

end Comparison.Local
end Vacuum.Global.Restart
