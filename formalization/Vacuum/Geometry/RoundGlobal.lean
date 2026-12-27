module

public import Vacuum.Geometry.RoundSwitch

/-!
From a true pair of optical charts related by the oriented dyad
transition to the qualitative boundedness of every required spin
word. Only finite regularity on the two charts is used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Filter Calc
open scoped Topology

variable {x : Vec} {m n : ℕ} {f g : Scalar} {J : List Slot} {u v : ℝ}
    {M N : Lorentz} {E F : Tetrad} {a : Slot}

theorem temporal_transition (hx : angles x ∈ punctured)
    (h : ∀ᶠ y in 𝓝 x, g (changeChart y) = changePhase y ^ m * f y)
    (ht : temporal J) (hf : ContDiffAt ℝ J.length f x)
    (hg : ContDiffAt ℝ J.length g (changeChart x)) :
    iter J g (changeChart x) = changePhase x ^ m * iter J f x := by
  induction J generalizing x with
  | nil => exact h.self_of_nhds
  | cons i J ih =>
    have hi := ht i (by simp)
    have hj : temporal J := fun j h => ht j (List.mem_cons.mpr (.inr h))
    have hm := (chart_smooth hx 1).differentiableAt one_ne_zero
    have he : iter J g ∘ changeChart =ᶠ[𝓝 x] fun y => changePhase y ^ m * iter J f y := by
      filter_upwards [angles.continuous.continuousAt.eventually (punctured_open.eventually_mem hx),
        eventually_eventually_nhds.mpr h,hf.eventually (Inputs.finite _),
        hm.continuousAt.eventually (hg.eventually (Inputs.finite _))] with y hy hh h₁ h₂
      exact ih hy hh hj (h₁.of_le (Nat.cast_le.mpr (by simp)))
        (h₂.of_le (Nat.cast_le.mpr (by simp)))
    have hu : DifferentiableAt ℝ (fun y => changePhase y ^ m) x :=
      (((unit_diff hx).comp x angles.differentiableAt).pow m)
    have hd := D_congr he (conormal i x)
    rw [D_comp _ (iter_diff J hg (by simp)) hm,chart_jet hx hi,
      D_product hu (iter_diff J hf (by simp)),phase_jet hx hi,zero_mul,zero_add] at hd
    exact hd

def joined (M N : Lorentz) (E F : Tetrad) (u v : ℝ) :=
  ∀ z ∈ punctured, TransitionAt M N E F changeChart changePhase (place u v z)

theorem transition_near (hj : TransitionAt M N E F changeChart changePhase x)
    (hl : FrameTwo M E x) (hr : FrameTwo N F (changeChart x)) :
    ∀ᶠ y in 𝓝 x, TransitionAt M N E F changeChart changePhase y := by
  filter_upwards [hj.isometry.germ,hl.frame_near,
    hj.isometry.diff.continuousAt.eventually hr.frame_near,
    eventually_eventually_nhds.mpr hj.normal,eventually_eventually_nhds.mpr hj.turn]
    with y hy he hf hv ht
  exact ⟨hy,he,hf,hv,ht⟩

theorem joined.shapes (hj : joined M N E F u v) (ha : Normal a) (ht : temporal J)
    (hl : ∀ z, Reserve M E n (place u v z)) (hr : ∀ z, Reserve N F n (place u v z))
    (hi : J.length ≤ n+1) :
    overlap 2 (cut J (shapeShear M E a) u v) (cut J (shapeShear N F a) u v) ∧
    overlap 0 (cut J (shapeScalar M E a) u v) (cut J (shapeScalar N F a) u v) := by
  have h (z : Point) (hz : z ∈ punctured) :
      angles (place u v z) ∈ punctured ∧
      Reserve N F n (changeChart (place u v z)) ∧
      changePhase (place u v z) = unit z := by
    rw [angle_place,transition,changePhase,angle_place]
    exact ⟨hz,hr _,rfl⟩
  constructor
  · intro z hz
    obtain ⟨hx,hh,hu⟩ := h z hz
    have hv := transition_near (hj z hz) (hl z).toFrameTwo hh.toFrameTwo
    have he := temporal_transition (m:=2) hx (hv.mono fun _ hy => hy.shear ha) ht
      ((shape_regular (hl z) a).1.of_le (Nat.cast_le.mpr hi))
      ((shape_regular hh a).1.of_le (Nat.cast_le.mpr hi))
    rw [transition,hu] at he
    exact he
  · intro z hz
    obtain ⟨hx,hh,hu⟩ := h z hz
    have hv := transition_near (hj z hz) (hl z).toFrameTwo hh.toFrameTwo
    have he := temporal_transition (m:=0) (f:=shapeScalar M E a) (g:=shapeScalar N F a)
      hx (hv.mono fun _ hy => by rw [pow_zero,one_mul,hy.scalar ha]) ht
      ((shape_regular (hl z) a).2.of_le (Nat.cast_le.mpr hi))
      ((shape_regular hh a).2.of_le (Nat.cast_le.mpr hi))
    rw [transition,hu] at he
    exact he

end Vacuum.Geometry.Spin.Spherical.Round
