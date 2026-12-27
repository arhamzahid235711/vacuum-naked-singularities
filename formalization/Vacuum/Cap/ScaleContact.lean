module

public import Vacuum.Cap.AngularGauge

/-!
# Compatibility of the scale and spherical changes of coordinates

Both gauge changes are applied to the actual metric and frame. Their
commutation includes the screen rotation. This supplies the transition
on a full neighborhood of each end cut when the controlled shells on
either side are joined.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Units

open Geometry Spin Spherical Round Calc Front Set Filter
open scoped Topology

variable {M N L R : Lorentz} {E F A B : Tetrad} {c : ℝ} {x : Vec}

@[simp] theorem normal₀ (r : ℝ) (y : Vec) : dilate r y 0 = r * y 0 := rfl
@[simp] theorem normal₁ (r : ℝ) (y : Vec) : dilate r y 1 = r * y 1 := rfl

@[simp] theorem angular (r : ℝ) (y : Vec) : angles (dilate r y) = angles y :=
  angle_place _ _ _

theorem commute (r : ℝ) (y : Vec) :
    changeChart (dilate r y) = dilate r (changeChart y) := by
  rw [change_apply,change_apply y,dilate_place,normal₀,normal₁,angular]

theorem joint (hx : angles x ∈ punctured) (r : ℝ) (v : Vec) :
    D (dilate r v) changeChart (dilate r x) = dilate r (D v changeChart x) := by
  have hy : angles (dilate r x) ∈ punctured := by rwa [angular]
  have ht : changeChart ∘ dilate r = dilate r ∘ changeChart := funext (commute r)
  have hd := congrArg (fun f => D v f x) ht
  rw [D_comp _ ((chart_smooth hy 1).differentiableAt one_ne_zero) (dilate r).differentiableAt,
    D_comp _ (dilate r).differentiableAt
      ((chart_smooth hx 1).differentiableAt one_ne_zero)] at hd
  simp only [D,ContinuousLinearMap.fderiv] at hd
  exact hd

theorem raw (ht : TransitionAt M N E F changeChart changePhase x) :
    ContactAt M N E F changeChart changePhase x :=
  ⟨ht.isometry.metric.self_of_nhds,ht.normal.self_of_nhds,ht.turn.self_of_nhds.1,
    ht.turn.self_of_nhds.2.1,ht.turn.self_of_nhds.2.2⟩

theorem raw_near (ht : TransitionAt M N E F changeChart changePhase x) :
    ∀ᶠ y in 𝓝 x, ContactAt M N E F changeChart changePhase y := by
  filter_upwards [ht.isometry.metric,ht.normal,ht.turn] with y hy hn hf
  exact ⟨hy,hn,hf.1,hf.2.1,hf.2.2⟩

variable (h : ScaleMatch c M L E A (dilate c) x)
    (g : ScaleMatch c N R F B (dilate c) (changeChart x))

include h in
theorem old (i : Slot) : dilate c (E i x) = c • A i (dilate c x) := by
  simpa only [D,ContinuousLinearMap.fderiv] using h.frame.self_of_nhds i

include g in
theorem frame {i : Slot} {u v : Vec} (hx : angles x ∈ punctured)
    (he : dilate c u = c • v)
    (hf : B i (changeChart (dilate c x)) = D v changeChart (dilate c x)) :
    F i (changeChart x) = D u changeChart x := by
  have hu := old g i
  rw [commute] at hf
  have hh : dilate c (F i (changeChart x)) = dilate c (D u changeChart x) := by
    rw [hu,hf,← joint hx,he]
    exact (map_smul _ _ _).symm
  simpa only [inverse g.positive] using congrArg (dilate c⁻¹) hh

include h g

theorem contact (hx : angles x ∈ punctured)
    (ht : ContactAt L R A B changeChart changePhase (dilate c x)) :
    ContactAt M N E F changeChart changePhase x := by
  have hp : changePhase (dilate c x) = changePhase x := by rw [changePhase,angular]; rfl
  refine ⟨?_,fun i hi => frame g hx (old h i) (ht.normal i hi),hp ▸ ht.phase,?_,?_⟩
  · intro a b
    have h₁ := h.isometry.pairing a b
    have h₂ := g.isometry.pairing (D a changeChart x) (D b changeChart x)
    have h₃ := ht.metric (dilate c a) (dilate c b)
    rw [commute,joint hx,joint hx] at h₃
    rw [M.scaled_pair] at h₁
    rw [N.scaled_pair] at h₂
    simp only [D,ContinuousLinearMap.fderiv] at h₁ h₂
    apply mul_left_cancel₀ (pow_ne_zero 2 h.positive.ne')
    exact h₂.symm.trans (h₃.trans h₁)
  · apply frame g hx _ ht.first
    rw [rotated₁,rotated₁,hp,map_sub,map_smul,map_smul,old h 2,old h 3]
    rw [smul_sub,smul_comm c,smul_comm c]
  apply frame g hx _ ht.second
  rw [rotated₂,rotated₂,hp,map_add,map_smul,map_smul,old h 2,old h 3]
  rw [smul_add,smul_comm c,smul_comm c]

omit g in
theorem adapted (hg : FrameAt L A (dilate c x)) : FrameAt M E x := by
  refine ⟨?_,fun i => derivative h _ (hg.diff i)⟩
  filter_upwards [h.germ,(dilate c).continuous.continuousAt.eventually hg.near] with y hy hh
  exact normalized hy hh

theorem transition (hx : angles x ∈ punctured)
    (ht : TransitionAt L R A B changeChart changePhase (dilate c x)) :
    TransitionAt M N E F changeChart changePhase x := by
  have hu : ∀ᶠ y in 𝓝 x, ContactAt M N E F changeChart changePhase y := by
    filter_upwards [Switch.here hx,h.germ,(chart_smooth hx 0).continuousAt.eventually g.germ,
      (dilate c).continuous.continuousAt.eventually (raw_near ht)] with y hy hf hg hh
    exact contact hf hg hy hh
  have hv := ht.right
  rw [commute] at hv
  exact ⟨⟨h.isometry.domain,g.isometry.domain,chart_smooth hx _,hu.mono fun _ hh => hh.metric⟩,
    adapted h ht.left,adapted g hv,hu.mono fun _ hh => hh.normal,
    hu.mono fun _ hh => ⟨hh.phase,hh.first,hh.second⟩⟩

end Vacuum.Cap.Units
