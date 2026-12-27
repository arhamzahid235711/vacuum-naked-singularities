module

public import Vacuum.Global.GapLower

/-!
# Size bounds for all transported derivatives

The curvature difference is measured using exactly the transported
orthonormal frame. In particular the inverse metric needed to recover
the vector-valued curvature difference causes no uncontrolled error.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart.Comparison
open Geometry

def W (C : Comparison) (v z x : Vec) : Vec :=
  C.N.R (C.Φ x) (C.J x C.U) (C.J x v) (C.J x z) - C.J x (C.M.R x C.U v z)

variable {C : Comparison} {x p : Vec}

theorem W_pair (h : Gauge C.M C.N C.Φ C.J C.U x) (v z a : Vec) :
    C.N.g (C.Φ x) (C.W v z x) (C.J x a) = C.Q x C.U v a z := by
  rw [W,map_sub,sub_apply,h.iso]
  rfl

namespace Local
variable (h : C.Local p)
include h

theorem WO (v z : Vec) : C.W v z =O[𝓝 p] C.R := by
  have hi (i) := Oscale ((h.QO (continuousAt_const (y := C.U))
    (continuousAt_const (y := v)) (h.cont i) (continuousAt_const (y := z))).const_mul_left
    (sign i)) (h.image_reg i).continuousAt
  apply (sumO hi).congr' _ EventuallyEq.rfl
  filter_upwards [h.gauge,h.frame] with x hx hf
  have he := (hx.push hf).expand (C.W v z x)
  simp only [ContinuousLinearMap.comp_apply,W_pair hx] at he
  exact he

theorem ΓO {Y : Vec → Vec} (hy : Y =O[𝓝 p] C.R) :
    (fun x => C.N.Γ (C.Φ x) (D C.U C.Φ x) (Y x)) =O[𝓝 p] C.R :=
  applyO (((C.N.Γ_diff h.here.tgt).continuousAt.comp h.φreg.continuousAt).clm_apply
    (D_diff C.U h.here.pos).continuousAt) hy

theorem R_AO (v z : Vec) :
    (fun x => C.N.R (C.Φ x) (C.J x C.U) (C.A v x) (C.J x z)) =O[𝓝 p] C.R := by
  have h₁ : ContDiffAt ℝ 1 (fun x => r₂ C.N (C.Φ x) (C.J x C.U) (C.J x z)) p := by
    apply Lorentz.regular_by_eval
    intro w
    exact R_slots h.here.tgt h.here.tgtReg h.φreg
      ((h.here.constant_vel C.U).of_le (by norm_num)) contDiffAt_const
      ((h.here.constant_vel z).of_le (by norm_num))
  exact applyO h₁.continuousAt (C.AO (continuousAt_const (y := v)))

theorem A_rate (v : Vec) : D C.U (C.A v) =O[𝓝 p] C.R := by
  have hk := C.KO (continuousAt_const (y := v) (x := p)) (continuousAt_const (y := C.U))
  have ha := C.AO (continuousAt_const (y := v) (x := p))
  apply (hk.sub (h.ΓO ha)).congr' _ EventuallyEq.rfl
  filter_upwards [h.gauge.eventually_nhds] with x hx
  exact (eq_sub_of_add_eq (first_evolves hx v)).symm

theorem K_rate (v z : Vec) : D C.U (C.K v z) =O[𝓝 p] C.R := by
  have hk := C.KO (continuousAt_const (y := v) (x := p)) (continuousAt_const (y := z))
  have hg := ((C.M.Γ_diff h.here.src).continuousAt.clm_apply
    (continuousAt_const (y := C.U))).clm_apply (continuousAt_const (y := z))
  have hh := C.KO (continuousAt_const (y := v)) hg
  apply ((((h.WO v z).add (h.R_AO v z)).add hh).sub (h.ΓO hk)).congr' _ EventuallyEq.rfl
  filter_upwards [h.gauge.eventually_nhds] with x hx
  have he := eq_sub_of_add_eq (second_evolves hx v z)
  rw [show D C.U (C.K v z) x = _ from he]
  have hv : D v C.Φ x = C.J x v + C.A v x := (add_sub_cancel _ _).symm
  rw [hv,C.N.R_add_mid]
  unfold W
  dsimp only [K]
  abel

theorem A_reg (v : Vec) : ContDiffAt ℝ 1 (C.A v) p :=
  (D_regular v h.here.pos (m := 1) (by norm_num)).sub
    ((h.here.constant_vel v).of_le (by norm_num))

theorem K_reg (v z : Vec) : ContDiffAt ℝ 1 (C.K v z) p := by
  have hj : ContDiffAt ℝ 1 C.J p := h.here.vel.of_le (by norm_num)
  have hd := (D_regular v h.here.vel (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := z))
  have hv := D_regular v h.here.pos (m := 1) (by norm_num)
  have hg := ((C.N.Γ_c1 h.here.tgt).comp p h.φreg).clm_apply hv
  have he := ((C.M.Γ_c1 h.here.src).clm_apply (contDiffAt_const (c := v))).clm_apply
    (contDiffAt_const (c := z))
  exact (hd.add (hg.clm_apply (hj.clm_apply contDiffAt_const))).sub (hj.clm_apply he)

theorem a_reg (i : Components) : ContDiffAt ℝ 1 (C.a i) p := by
  rcases i with ⟨i,j⟩ | ⟨⟨i,l⟩,j⟩
  · exact contDiffAt_pi.mp (h.A_reg (axis i)) j
  · exact contDiffAt_pi.mp (h.K_reg (axis i) (axis l)) j

theorem a_rate (i : Components) : D C.U (C.a i) =O[𝓝 p] C.R := by
  rcases i with ⟨i,j⟩ | ⟨⟨i,l⟩,j⟩
  · apply (isBigO_pi.mp (h.A_rate (axis i)) j).congr' _ EventuallyEq.rfl
    filter_upwards [h.nearby] with x hx
    exact (D_component C.U j (hx.here.first_diff (axis i))).symm
  · apply (isBigO_pi.mp (h.K_rate (axis i) (axis l)) j).congr' _ EventuallyEq.rfl
    filter_upwards [h.nearby] with x hx
    exact (D_component C.U j (hx.here.second_diff (axis i) (axis l))).symm

end Local
end Vacuum.Global.Restart.Comparison
