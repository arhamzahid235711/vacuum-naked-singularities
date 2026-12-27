module

public import Vacuum.Global.SpatialAgreement

/-!
# One-sided traces from separate regular timelike charts

The regular coordinate input is the map into (t,x), not into
(proper time, x). At the axis t−‖x‖ need not be differentiable.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X Y I J B C E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Ambient X I} {N : Ambient Y J} {a : X → B} {b : Y → C} {p : B} {q : C}
  {S : Rim M a p} {R : Rim N b q}

theorem Rim.Trace.of_extension {F : B → C} {f : R4 → R4}
    (h₀ : F p = q) (hc : ContinuousAt F p) (hd : ContDiffAt ℝ 1 f (S.coord p))
    (he : ∀ᶠ z in 𝓝 p, f (S.coord z) = R.coord (F z)) :
    Nonempty (S.Trace R F) := by
  obtain ⟨U,hs,ho,hp⟩ := mem_nhds_iff.mp
    (he.and (S.cont.eventually (hd.eventually (by norm_num))))
  refine ⟨⟨U,ho.mem_nhds hp,h₀,hc,f,fderiv ℝ f,fun _ hz => (hs hz).1,?_,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ((hs hz).2.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rintro _ ⟨z,hz,rfl⟩
  exact ((hs hz).2.continuousAt_fderiv one_ne_zero).continuousWithinAt

namespace Cone.Marked

variable {P : Marked a E} {Q : Marked b E}

structure Coordinates (P : Marked a E) (S : Rim M a p) where
  f : R4 → ℝ × E
  J : R4 ≃L[ℝ] ℝ × E
  regular : ContDiffAt ℝ 1 f (S.coord p)
  diff : HasFDerivAt f J.toContinuousLinearMap (S.coord p)
  represents : ∀ᶠ z in 𝓝 p, f (S.coord z) = P.tx z

namespace Coordinates

variable (H : P.Coordinates S)

def inv : ℝ × E → R4 := H.regular.localInverse H.diff one_ne_zero

theorem inverse : ∀ᶠ z in 𝓝 p, H.inv (P.tx z) = S.coord z := by
  have hi : ∀ᶠ y in 𝓝 (S.coord p), H.inv (H.f y) = y :=
    (H.regular.hasStrictFDerivAt H.diff one_ne_zero).eventually_left_inverse
  filter_upwards [H.represents,S.cont.eventually hi] with z he hz
  rwa [← he]

theorem inv_regular : ContDiffAt ℝ 1 H.inv (P.tx p) := by
  rw [← H.represents.self_of_nhds]
  exact H.regular.to_localInverse H.diff one_ne_zero

theorem inv_deriv : HasFDerivAt H.inv H.J.symm.toContinuousLinearMap (P.tx p) := by
  rw [← H.represents.self_of_nhds]
  exact HasFDerivAt.of_local_left_inverse (f' := H.J)
    (H.regular.to_localInverse H.diff one_ne_zero).continuousAt
    (by unfold inv; rw [H.regular.localInverse_apply_image H.diff one_ne_zero]; exact H.diff)
    (H.regular.hasStrictFDerivAt H.diff one_ne_zero).eventually_right_inverse

omit [NormedSpace ℝ E] in
theorem tx_eq (P : Marked a E) (Q : Marked b E) {z : B}
    (hz : z ∈ (P.identify Q).source) :
    Q.tx (P.identify Q z) = P.tx z := by
  have h : Q.chart.symm (P.identify Q z) = P.chart.symm z := Q.chart.left_inv hz.2
  simp only [tx,t,x,τ,h]

include H in
theorem trace {R : Rim N b (P.identify Q p)} (K : Q.Coordinates R)
    (hp : p ∈ P.mark) : Nonempty (S.Trace R (P.identify Q)) := by
  have hs := (P.attachment Q).source hp
  have hc := (P.identify Q).continuousAt hs
  have hk := K.inv_regular
  rw [tx_eq P Q hs,← H.represents.self_of_nhds] at hk
  apply Rim.Trace.of_extension (f := K.inv ∘ H.f) rfl hc (hk.comp _ H.regular)
  filter_upwards [H.represents,(P.identify Q).open_source.mem_nhds hs,
    hc.eventually K.inverse] with z hz hs' he
  rw [Function.comp_apply,hz,← tx_eq P Q hs',he]

end Coordinates
end Cone.Marked
end Vacuum.Global
