module

public import Vacuum.Global.RimMetric

/-!
# The marked null tangent hyperplane at every positive label

The null direction of radius ‖x‖ has components (‖x‖,x) in the
synchronous coordinates. All vectors perpendicular to it are obtained
by varying the spatial parameter of the marked map itself.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Vacuum.Global.Cone.Marked

variable {X I B E : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Ambient X I} {a : X → B} {p : B} {P : Marked a E}
  {S : Rim M a p} {x : E}

theorem radial_deriv {v : E} {γ : ℝ → E} (h : HasDerivAt γ v 0) (h₀ : γ 0 ≠ 0) :
    HasDerivAt (fun t => ‖γ t‖) (⟪γ 0,v⟫ / ‖γ 0‖) 0 := by
  have hsq := h.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₀))
  have he : (fun r => √(‖γ r‖ ^ 2)) = fun r => ‖γ r‖ := by
    funext r
    exact Real.sqrt_sq (norm_nonneg _)
  rwa [he,Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num)] at hsq

namespace Coordinates
variable (H : P.Coordinates S) (K : P.Synchronous M)

theorem tangent (hx : x ≠ 0) (hp : P.chart (toCone x) = p)
    {v : R4} (hv : ⟪x,(H.J v).2⟫ = ‖x‖*(H.J v).1) :
    ∃ σ : ℝ → B, σ 0 = p ∧ ContinuousAt σ 0 ∧ (∀ᶠ t in 𝓝 0, σ t ∈ P.mark) ∧
      HasDerivAt (S.coord ∘ σ) v 0 := by
  let γ (s : ℝ) := x + s • (H.J v).2
  have hd : HasDerivAt γ (H.J v).2 0 := by
    simpa [γ] using ((hasDerivAt_id' (0:ℝ)).smul_const (H.J v).2).const_add x
  have h₀ : γ 0 = x := by simp [γ]
  let σ := P.chart ∘ toCone ∘ γ
  have hσ : σ 0 = p := by simp only [σ,Function.comp_apply,h₀,hp]
  have hc : ContinuousAt σ 0 :=
    (P.chart.continuousAt (P.cone (γ 0))).comp (f := toCone ∘ γ) (x := 0)
      (continuousAt_const.prodMk hd.continuousAt)
  refine ⟨σ,hσ,hc,Eventually.of_forall fun t => ⟨γ t,rfl⟩,?_⟩
  have hr := radial_deriv hd (by rwa [h₀])
  rw [h₀,hv,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx)] at hr
  have ht : HasDerivAt (P.tx ∘ σ) (H.J v) 0 := by
    apply (hr.prodMk hd).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => P.tx_zero _
  have hi : HasFDerivAt H.inv H.J.symm.toContinuousLinearMap ((P.tx ∘ σ) 0) := by
    rw [Function.comp_apply,hσ]
    exact H.inv_deriv
  have hh := hi.comp_hasDerivAt 0 ht
  rw [ContinuousLinearEquiv.coe_coe,H.J.symm_apply_apply] at hh
  have hlim : Tendsto σ (𝓝 0) (𝓝 p) := hσ ▸ hc.tendsto
  exact hh.congr_of_eventuallyEq ((hlim.eventually H.inverse).mono fun _ he => he.symm)

include H K in
theorem face (hx : x ≠ 0) (hp : P.chart (toCone x) = p) (A : S.Entry) :
    S.NullFace P.mark := by
  let L := H.J.symm (‖x‖,x)
  have hl : H.J L = (‖x‖,x) := H.J.apply_symm_apply _
  have h₀ : L ≠ 0 := by
    intro he
    rw [he,map_zero] at hl
    exact hx (congrArg Prod.snd hl.symm)
  have hmark : p ∈ P.mark := ⟨x,hp⟩
  have he (v : R4) : S.g L v = -‖x‖*(H.J v).1 + ⟪x,(H.J v).2⟫ := by
    rw [H.metric K hmark A,hl,← K.radius, hp]
  refine ⟨L,h₀,?_,?_⟩
  · rw [he,hl,real_inner_self_eq_norm_sq]
    ring
  intro v hv
  rw [he] at hv
  exact H.tangent hx hp (by linarith only [hv])

end Coordinates
end Vacuum.Global.Cone.Marked
