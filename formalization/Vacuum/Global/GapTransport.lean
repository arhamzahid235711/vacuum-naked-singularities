module

public import Vacuum.Global.GaugedMap

/-!
# Equations for the first and second errors

The first error compares dΦ with J; the second is the covariant
derivative of J in the spatial directions. Commuting the pullback
connection introduces the curvature difference with the same sign
as the commutator convention in Vacuum.Geometry.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

def firstGap (Φ : Vec → Vec) (J : Vec → Matrix4) (v x : Vec) : Vec :=
  D v Φ x - J x v

def secondGap (M N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4) (v z x : Vec) : Vec :=
  D v J x z + N.Γ (Φ x) (D v Φ x) (J x z) - J x (M.Γ x v z)

def tensorGap (M N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4)
    (x a b c d : Vec) : ℝ :=
  N.rm (Φ x) (J x a) (J x b) (J x c) (J x d) - M.rm x a b c d

variable {M N : Lorentz} {Φ : Vec → Vec} {J : Vec → Matrix4} {U x : Vec}

theorem cov_sub {F G : Vec → Vec} (N : Lorentz) (Φ : Vec → Vec) (u : Vec)
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    N.cov Φ u (fun y => F y - G y) x = N.cov Φ u F x - N.cov Φ u G x := by
  simp only [Lorentz.cov,D_sub u hf hg,map_sub]
  abel

namespace Gauge
variable (h : Gauge M N Φ J U x)
include h

theorem second_eq (v z : Vec) :
    secondGap M N Φ J v z x =
      N.cov Φ v (fun y => J y z) x - J x (M.Γ x v z) := by
  rw [Lorentz.cov,D_apply_const _ h.vel_diff]
  rfl

theorem second_U (z : Vec) : secondGap M N Φ J U z x = 0 := by
  rw [h.second_eq,h.parallel_cov,sub_self]

theorem cov_J {Z : Vec → Vec} (hZ : DifferentiableAt ℝ Z x) (v : Vec) :
    N.cov Φ v (fun y => J y (Z y)) x =
      J x (M.cov id v Z x) + secondGap M N Φ J v (Z x) x := by
  rw [Lorentz.cov,D_apply _ h.vel_diff hZ,Lorentz.cov,D_id,id_eq,secondGap,map_add]
  abel

theorem first_diff (v : Vec) : DifferentiableAt ℝ (firstGap Φ J v) x :=
  (D_diff v h.pos).fun_sub (h.constant_diff v)

theorem second_diff (v z : Vec) : DifferentiableAt ℝ (secondGap M N Φ J v z) x := by
  have h₁ := (D_diff v h.vel).clm_apply (differentiableAt_const z)
  have h₂ := (((N.Γ_diff h.tgt).comp x h.pos_diff).clm_apply (D_diff v h.pos)).clm_apply
    (h.constant_diff z)
  have h₃ := ((M.Γ_diff h.src).clm_apply (differentiableAt_const v)).clm_apply
    (differentiableAt_const z)
  exact (h₁.fun_add h₂).fun_sub (h.vel_diff.clm_apply h₃)

end Gauge

theorem first_evolves (hg : ∀ᶠ y in 𝓝 x, Gauge M N Φ J U y) (v : Vec) :
    N.cov Φ U (firstGap Φ J v) x = secondGap M N Φ J v U x := by
  have h := hg.self_of_nhds
  have he : D U Φ =ᶠ[𝓝 x] fun y => J y U := hg.mono fun _ hy => hy.move
  unfold firstGap
  rw [cov_sub _ _ _ (D_diff v h.pos) (h.constant_diff v),
    N.cov_torsion h.tgt h.pos,N.cov_congr _ he,h.parallel_cov,h.second_eq,M.Γ_symm h.src]

theorem second_evolves (hg : ∀ᶠ y in 𝓝 x, Gauge M N Φ J U y) (v z : Vec) :
    N.cov Φ U (secondGap M N Φ J v z) x =
      N.R (Φ x) (J x U) (D v Φ x) (J x z) - J x (M.R x U v z) +
      secondGap M N Φ J v (M.Γ x U z) x := by
  have h := hg.self_of_nhds
  let Y : Vec → Vec := fun y => J y z
  let Z (a y : Vec) := M.Γ y a z
  have hZ (a) : DifferentiableAt ℝ (Z a) x :=
    ((M.Γ_diff h.src).clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const z)
  have h₁ : secondGap M N Φ J v z =ᶠ[𝓝 x]
      fun y => N.cov Φ v Y y - J y (Z v y) := hg.mono fun _ hy => hy.second_eq v z
  have h₂ : N.cov Φ U Y =ᶠ[𝓝 x] fun y => J y (Z U y) := hg.mono fun _ hy => hy.parallel_cov z
  have h₃ := N.cov_comm h.tgt h.pos (h.constant_vel z) U v
  have h₄ := M.cov_comm (σ := id) (Y := fun _ => z) (p := x)
    h.src contDiffAt_id contDiffAt_const U v
  have he (a : Vec) : M.cov id a (fun _ => z) = Z a := by
    funext y
    simp [Lorentz.cov,Z]
  rw [he,he,D_id,D_id,id_eq] at h₄
  change N.cov Φ U (N.cov Φ v Y) x - N.cov Φ v (N.cov Φ U Y) x = _ at h₃
  rw [N.cov_congr _ h₂,h.cov_J (hZ U),h.move] at h₃
  rw [N.cov_congr _ h₁,cov_sub _ _ _ (N.cov_diff h.tgt h.pos (h.constant_vel z) v)
    (h.vel_diff.clm_apply (hZ v)),h.cov_J (hZ v),h.second_U,← h₄,map_sub]
  rw [sub_eq_iff_eq_add.mp h₃]
  dsimp only [Y,Z]
  abel

end Vacuum.Global.Restart
