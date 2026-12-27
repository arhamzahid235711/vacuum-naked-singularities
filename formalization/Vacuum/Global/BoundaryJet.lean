module

public import Vacuum.Global.CrossingBridge
public import Vacuum.Global.ConformalSign

/-!
# Metric and connection agreement up to the disk

This is a pointwise two-jet statement. It deliberately does not ask
for a metric equality in a two-sided open neighborhood.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

structure BoundaryJet (D E : CoordinateData) (H : R4 → R4) (x : R4) : Prop where
  src : D.LeviAt x
  tgt : E.LeviAt (H x)
  reg : ContDiffAt ℝ 2 H x
  metric : ∀ u v, D.g x u v = E.g (H x) (fderiv ℝ H x u) (fderiv ℝ H x v)
  future : E.g (H x) (E.T (H x)) (fderiv ℝ H x (D.T x)) < 0
  connection : ∀ u v,
    fderiv ℝ (fderiv ℝ H) x u v + E.Γ (H x) (fderiv ℝ H x u) (fderiv ℝ H x v) =
      fderiv ℝ H x (D.Γ x u v)

namespace BoundaryJet
variable {D E : CoordinateData} {H : R4 → R4} {x : R4}

theorem of_frequently (hD : D.LeviAt x) (hE : E.LeviAt (H x))
    (h : ContDiffAt ℝ 2 H x) (hseq : ∃ᶠ y in 𝓝 x, IsometryJet D E H y) :
    BoundaryJet D E H x := by
  have hJ := h.continuousAt_fderiv (by norm_num)
  have hH₁ := h.continuousAt
  have hE₁ := hE.metric.comp hH₁
  have hm (u v : R4) : D.g x u v = E.g (H x) (fderiv ℝ H x u) (fderiv ℝ H x v) := by
    have h₁ := (hD.metric.clm_apply (continuousAt_const (y := u))).clm_apply
      (continuousAt_const (y := v))
    have h₂ := (hE₁.clm_apply (hJ.clm_apply (continuousAt_const (y := u)))).clm_apply
      (hJ.clm_apply (continuousAt_const (y := v)))
    exact tendsto_nhds_unique_of_frequently_eq h₁.tendsto h₂.tendsto
      (hseq.mono fun _ hy => hy.metric_at u v)
  refine ⟨hD,hE,h,hm,?_,?_⟩
  · have ht := (hE₁.clm_apply (hE.time.comp hH₁)).clm_apply (hJ.clm_apply hD.time)
    have hn := hE.signature.time_pair_ne hE.orient
      (show E.g (H x) (fderiv ℝ H x (D.T x)) (fderiv ℝ H x (D.T x)) < 0 from
        (hm _ _).symm.trans_lt hD.orient)
    exact lt_of_le_of_ne (le_of_not_gt fun hv =>
      (hseq.and_eventually (ht.tendsto.eventually (eventually_gt_nhds hv))).exists.elim
        fun _ hh => hh.1.future.not_ge hh.2.le) hn
  intro u v
  have h₂ := (h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have hA := (h₂.clm_apply (continuousAt_const (y := u))).clm_apply (continuousAt_const (y := v))
  have hB := ((hE.symbol.comp hH₁).clm_apply (hJ.clm_apply (continuousAt_const (y := u)))).clm_apply
    (hJ.clm_apply (continuousAt_const (y := v)))
  have hC := hJ.clm_apply ((hD.symbol.clm_apply (continuousAt_const (y := u))).clm_apply
    (continuousAt_const (y := v)))
  exact tendsto_nhds_unique_of_frequently_eq (hA.add hB).tendsto hC.tendsto
    (hseq.mono fun _ hy => hy.connection u v)

theorem invertible (h : BoundaryJet D E H x) : (fderiv ℝ H x).IsInvertible := by
  let J := fderiv ℝ H x
  have hi : Function.Injective J := by
    intro u v he
    apply sub_eq_zero.mp
    apply h.src.signature.nondegenerate
    intro y
    rw [h.metric]
    change E.g (H x) (J (u - v)) (J y) = 0
    rw [map_sub,he,sub_self,map_zero]
    rfl
  have hs := LinearMap.surjective_of_injective (f := J.toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem timelike (h : BoundaryJet D E H x) {w : R4} (hw : D.timelike x w) :
    E.timelike (H x) (fderiv ℝ H x w) := by
  have hT : E.timelike (H x) (fderiv ℝ H x (D.T x)) :=
    ⟨(h.metric _ _).symm.trans_lt h.src.orient,h.future⟩
  have h₁ := (h.metric _ _).symm.trans_lt hw.1
  have h₂ := (h.metric _ _).symm.trans_lt hw.2
  have h₃ : E.g (H x) (fderiv ℝ H x (D.T x)) (E.T (H x)) < 0 :=
    (h.tgt.signature.symm _ _).trans_lt h.future
  exact ⟨h₁,h.tgt.signature.timelike_pair hT.1 ⟨h.tgt.orient,h₃⟩ ⟨h₁,h₂⟩⟩

/-- Equality of the full differentiated pullback for constant
coordinate vectors. This includes all normal derivatives. -/
theorem first_metric (h : BoundaryJet D E H x) (w u v : R4) :
    fderiv ℝ D.g x w u v =
      E.g (H x) (fderiv ℝ H x u) (fderiv ℝ (fderiv ℝ H) x w v) +
      (E.g (H x) (fderiv ℝ (fderiv ℝ H) x w u) (fderiv ℝ H x v) +
        fderiv ℝ E.g (H x) (fderiv ℝ H x w) (fderiv ℝ H x u) (fderiv ℝ H x v)) := by
  rw [h.src.compat,h.tgt.compat,h.metric,h.metric,← h.connection,← h.connection]
  have add (a b : R4 →L[ℝ] ℝ) (u : R4) : (a+b) u = a u + b u := rfl
  simp only [map_add,add]
  ring

end BoundaryJet
end Vacuum.Global
