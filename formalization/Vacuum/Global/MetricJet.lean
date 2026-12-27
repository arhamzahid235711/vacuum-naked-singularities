module

public import Vacuum.Global.TimelikeLength
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Differentiable metric-preserving chart maps

No continuity of the first derivative is assumed. The inverse map
exists as a local homeomorphism in this step.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

structure MetricJet (A B : CoordinateData) (f : R4 → R4) (x : R4) : Prop where
  src : A.RegularAt x
  tgt : B.RegularAt (f x)
  diff : DifferentiableAt ℝ f x
  metric : ∀ v w, A.g x v w = B.g (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)
  future : B.g (f x) (B.T (f x)) (fderiv ℝ f x (A.T x)) < 0

namespace MetricJet
variable {A B : CoordinateData} {x : R4} {f : R4 → R4}

theorem onto (h : MetricJet A B f x) :
    ∃ J : R4 ≃L[ℝ] R4, fderiv ℝ f x = J.toContinuousLinearMap := by
  let J := fderiv ℝ f x
  have hi : Function.Injective J := by
    intro u v e
    apply sub_eq_zero.mp
    apply h.src.signature.nondegenerate
    intro y
    rw [h.metric]
    change B.g (f x) (J (u - v)) (J y) = 0
    rw [map_sub,e,sub_self,map_zero]
    rfl
  have hs := LinearMap.surjective_of_injective (f := J.toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem push (h : MetricJet A B f x) {v : R4} (hv : A.timelike x v) :
    B.timelike (f x) (fderiv ℝ f x v) := by
  let U := fderiv ℝ f x (A.T x)
  have ht : B.g (f x) U U < 0 := (h.metric _ _).symm.trans_lt h.src.orient
  have h₁ : FutureTimelike (B.g (f x)) U (B.T (f x)) :=
    ⟨h.tgt.orient,(h.tgt.signature.symm _ _).trans_lt h.future⟩
  have h₂ : FutureTimelike (B.g (f x)) U (fderiv ℝ f x v) :=
    ⟨(h.metric _ _).symm.trans_lt hv.1,(h.metric _ _).symm.trans_lt hv.2⟩
  exact ⟨h₂.1,h.tgt.signature.timelike_pair ht h₁ h₂⟩

theorem inverse {F : OpenPartialHomeomorph R4 R4} (h : MetricJet A B F x) (hx : x ∈ F.source) :
    MetricJet B A F.symm (F x) := by
  obtain ⟨J,hJ⟩ := h.onto
  have hd := h.diff.hasFDerivAt
  rw [hJ] at hd
  have hi := F.hasFDerivAt_symm (f' := J) (F.map_source hx) (by
    rw [F.left_inv hx]
    exact hd)
  refine ⟨h.tgt,by rw [F.left_inv hx]; exact h.src,hi.differentiableAt,?_,?_⟩
  · intro v w
    rw [F.left_inv hx,h.metric,hJ,hi.fderiv]
    simp
  rw [F.left_inv hx,h.metric,hJ,hi.fderiv,h.tgt.signature.symm]
  simpa [hJ] using h.future

theorem inverse_near {F : OpenPartialHomeomorph R4 R4}
    (h : ∀ᶠ y in 𝓝 x, MetricJet A B F y) (hx : x ∈ F.source) :
    ∀ᶠ z in 𝓝 (F x), MetricJet B A F.symm z := by
  have ht : Tendsto F.symm (𝓝 (F x)) (𝓝 x) := by
    simpa only [F.left_inv hx] using (F.symm.continuousAt (F.map_source hx)).tendsto
  filter_upwards [ht.eventually h,F.open_target.mem_nhds (F.map_source hx)] with z hz h'
  have hh := hz.inverse (F.map_target h')
  rwa [F.right_inv h'] at hh

end MetricJet
end Vacuum.Global
