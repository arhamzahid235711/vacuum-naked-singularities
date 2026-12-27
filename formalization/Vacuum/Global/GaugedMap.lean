module

public import Vacuum.Global.MetricTransport
public import Vacuum.Geometry.CovariantCurvature

/-!
# Straight transport in the Lorentz curvature language

Only C³ metric regularity is used for the local differential estimates.
The C³ continuation representative has already been obtained using the
higher regularity in the comparison problem.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

structure Gauge (M N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4) (U x : Vec) : Prop where
  src : x ∈ M.domain
  tgt : Φ x ∈ N.domain
  srcReg : ContDiffAt ℝ 3 M.g x
  tgtReg : ContDiffAt ℝ 3 N.g (Φ x)
  pos : ContDiffAt ℝ 2 Φ x
  vel : ContDiffAt ℝ 2 J x
  iso : ∀ v w, N.g (Φ x) (J x v) (J x w) = M.g x v w
  move : D U Φ x = J x U
  parallel : ∀ v, D U J x v = J x (M.Γ x U v) - N.Γ (Φ x) (J x U) (J x v)

variable {M N : Lorentz} {Φ H : Vec → Vec} {J : Vec → Matrix4}
    {U x p : Vec} {L : Vec → ℝ} {T T' : Vec → Vec}

theorem gauged (hL : transverse L U p) (hH : ContDiffAt ℝ 3 H p)
    (hM : Oriented M T) (hN : Oriented N T')
    (hp : p ∈ M.domain) (hq : H p ∈ N.domain)
    (h₁ : ContDiffAt ℝ 3 M.g p) (h₂ : ContDiffAt ℝ 3 N.g (H p))
    (hh : ∀ᶠ x in 𝓝 p, L p < L x → IsometryJet (orientedData M T) (orientedData N T') H x) :
    ∃ Φ J, Φ p = H p ∧ J p = fderiv ℝ H p ∧
      (∀ᶠ x in 𝓝 p, Gauge M N Φ J U x) ∧
      (∀ᶠ x in 𝓝 p, L p < L x → Φ x = H x ∧ J x = fderiv ℝ H x) := by
  have hD : ContDiffAt ℝ 2 (orientedData M T).Γ p := M.Γ_c2 hp h₁
  have hE : ContDiffAt ℝ 2 (orientedData N T').Γ (H p) := N.Γ_c2 hq h₂
  obtain ⟨Φ,J,h⟩ := guide hL hH hD hE hh
  have hu := M.isOpen.eventually_mem hp
  have hv := N.isOpen.eventually_mem hq
  have hiso := h.metric hL (hu.mono fun _ hx => (hM.regular hx).1)
    (hv.mono fun _ hx => (hN.regular hx).1) (hD.of_le (by norm_num)) hh
  have ht : Tendsto Φ (𝓝 p) (𝓝 (H p)) := h.center ▸ h.pos.continuousAt.tendsto
  refine ⟨Φ,J,h.center,h.linear,?_,h.side⟩
  filter_upwards [hu,ht.eventually hv,h₁.eventually (by norm_num),
    ht.eventually (h₂.eventually (by norm_num)),h.pos.eventually (by norm_num),
    h.vel.eventually (by norm_num),hiso,h.eqn] with x hx hy hd he hΦ hJ hi hg
  have hs := slots (hΦ.differentiableAt (by norm_num)) (hJ.differentiableAt (by norm_num)) hg
  exact ⟨hx,hy,hd,he,hΦ,hJ,hi,(hs 0).1,fun v => (hs v).2⟩

namespace Gauge
variable (h : Gauge M N Φ J U x)
include h

theorem invertible : (J x).IsInvertible := by
  have hi : Function.Injective (J x) := by
    intro u v he
    apply sub_eq_zero.mp
    apply (lorentz_signature M h.src).nondegenerate
    intro y
    rw [← h.iso,map_sub,he,sub_self,map_zero]
    rfl
  have hs := LinearMap.surjective_of_injective (f := (J x).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective (J x).toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem pos_diff : DifferentiableAt ℝ Φ x := h.pos.differentiableAt (by norm_num)

theorem vel_diff : DifferentiableAt ℝ J x := h.vel.differentiableAt (by norm_num)

theorem constant_vel (v : Vec) : ContDiffAt ℝ 2 (fun y => J y v) x :=
  h.vel.clm_apply contDiffAt_const

theorem constant_diff (v : Vec) : DifferentiableAt ℝ (fun y => J y v) x :=
  h.vel_diff.clm_apply (differentiableAt_const v)

theorem parallel_cov (v : Vec) :
    N.cov Φ U (fun y => J y v) x = J x (M.Γ x U v) := by
  rw [Lorentz.cov,D_apply_const U h.vel_diff,h.move,h.parallel,sub_add_cancel]

end Gauge
end Vacuum.Global.Restart
