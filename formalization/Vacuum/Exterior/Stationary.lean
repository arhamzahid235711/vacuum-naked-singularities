module

public import Vacuum.Exterior.MetricDecay

/-!
# Frozen shear from the stationary incoming trace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

variable {A : Front} {κ : ℝ} (S : A.Push κ)

theorem h_symmetric (hc : A.compatible κ) (z : Label) :
    (A.h z).transpose = A.h z := (hc z).2.2.2.2.1

theorem h_trace (hc : A.compatible κ) (z : Label) :
    tr A.g A.h z = 0 := (hc z).2.2.2.2.2

theorem stationary (hc : A.compatible κ) (ha : Differentiable ℝ A.h) :
    Travel.generator A.b (A.operator κ) A.h = A.shearSource := by
  funext z
  rw [A.generator_eq (ha z) (h_symmetric hc z)]
  exact (hc z).2.2.2.1

theorem time_shear (hc : A.compatible κ) (ha : Differentiable ℝ A.h)
    (x : Label) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => S.apply A.h t x) (S.apply A.shearSource s x) (Ici 0) s := by
  rw [← stationary hc ha]
  exact S.time_deriv ha hs x

include S in
theorem source_geometry (R : A.Regular κ) (hc : A.compatible κ) (ha : Differentiable ℝ A.h)
    (x : Label) : (A.shearSource x).transpose = A.shearSource x ∧
      tr A.g A.shearSource x = 0 := by
  have hd := time_shear S hc ha x (s := 0) le_rfl
  rw [S.zero] at hd
  have hu := uniqueDiffWithinAt_Ici (0:ℝ)
  constructor
  · have hp := Sheet.transpose.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have he : HasDerivWithinAt (fun t => S.apply A.h t x)
        ((A.shearSource x).transpose) (Ici 0) 0 :=
      hp.congr (fun _ ht => (transport_sym S R.slot (h_symmetric hc) ht x).symm)
        (transport_sym S R.slot (h_symmetric hc) le_rfl x).symm
    exact (he.derivWithin hu).symm.trans (hd.derivWithin hu)
  · let T := Sheet.tr.comp (ContinuousLinearMap.mul ℝ Screen (A.g x)⁻¹)
    have he (t : ℝ) (ht : 0 ≤ t) : T (S.apply A.h t x) = 0 := by
      change Sheet.tr (_ * _) = _
      rw [Sheet.tr_apply,Sheet.contract_trace (R.positive _)]
      exact transport_trace S R (h_trace hc) ht x
    have hp := T.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have hw : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) (T (A.shearSource x)) (Ici 0) 0 :=
      hp.congr (fun t ht => (he t ht).symm) (he 0 le_rfl).symm
    have hh := (hw.derivWithin hu).symm.trans
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.derivWithin hu)
    change Sheet.tr ((A.g x)⁻¹ * A.shearSource x) = 0 at hh
    rwa [Sheet.tr_apply,Sheet.contract_trace (R.positive _)] at hh


def shearTime (s : ℝ) (x : Label) : Screen := A.h x - S.apply A.h s x

theorem terminal_time : shearTime S 0 = 0 := by
  funext x
  simp [shearTime,S.zero]

theorem time_sym (R : A.Regular κ) (hc : A.compatible κ)
    {s : ℝ} (hs : 0 ≤ s) (x : Label) :
    (shearTime S s x).transpose = shearTime S s x := by
  rw [shearTime, Matrix.transpose_sub,h_symmetric hc,
    transport_sym S R.slot (h_symmetric hc) hs]

theorem time_trace (R : A.Regular κ) (hc : A.compatible κ)
    {s : ℝ} (hs : 0 ≤ s) (x : Label) : tr A.g (shearTime S s) x = 0 := by
  change (∑ i, ∑ j, (A.g x)⁻¹ i j * shearTime S s x i j) = 0
  rw [← Sheet.contract_trace (R.positive x) _,shearTime,mul_sub,Matrix.trace_sub,
    Sheet.contract_trace (R.positive _) _,Sheet.contract_trace (R.positive _) _]
  exact sub_eq_zero.mpr ((h_trace hc _).trans (transport_trace S R (h_trace hc) hs x).symm)

theorem time_equation (R : A.Regular κ) (hc : A.compatible κ)
    (ha : ContDiff ℝ (1:ℕ) A.h) (hb : ContDiff ℝ (2:ℕ) A.b)
    (hl : ContDiff ℝ (2:ℕ) (A.spin κ)) {s : ℝ} (hs : 0 ≤ s) (x : Label) :
    HasDerivWithinAt (fun t => shearTime S t x)
      (A.transport (shearTime S s) κ x - A.shearSource x) (Ici 0) s := by
  have ha' := ha.differentiable (by simp)
  have ho := A.regular_operator hl
  have hd := (S.smooth (n := 1) hb ho ha hs).differentiable (by simp)
  have hf : Differentiable ℝ (shearTime S s) := ha'.sub hd
  have hg : Travel.generator A.b (A.operator κ) (shearTime S s) x =
      Travel.generator A.b (A.operator κ) A.h x -
      Travel.generator A.b (A.operator κ) (S.apply A.h s) x := by
    unfold Travel.generator
    change A.operator κ x (A.h x - S.apply A.h s x) +
      fderiv ℝ (A.h - S.apply A.h s) x (A.b x) = _
    rw [map_sub,fderiv_sub (ha' x) (hd x), sub_apply]
    abel
  rw [← A.generator_eq (hf x) (time_sym S R hc hs x),hg,
    ← S.intertwine hb ho ha hs x,stationary hc ha',sub_right_comm,sub_self,zero_sub]
  exact (time_shear S hc ha' x hs).const_sub _


theorem increment_bound (R : A.Regular κ) (hc : A.compatible κ)
    (ha : Differentiable ℝ A.h) (hd : ∀ z, A.σ κ z ≤ 0)
    {B : ℝ} (hB : ∀ z, ‖(A.g z)⁻¹ * A.shearSource z‖ ≤ B)
    {s : ℝ} (hs : 0 ≤ s) (x : Label) :
    ‖shearTime S s x * (A.g x)⁻¹‖ ≤ price (A.g x) * B * s := by
  let f (t : ℝ) := (A.g x)⁻¹ * S.apply A.h t x
  let D (t : ℝ) := (A.g x)⁻¹ * S.apply A.shearSource t x
  have hf (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt f (D t) (Ici 0) t :=
    (time_shear S hc ha x ht).const_mul _
  have hh := source_geometry S R hc ha
  have hD (t : ℝ) (ht : t ∈ Ici 0) : ‖D t‖ ≤ price (A.g x)*B := by
    have hz := transport_bound S R (fun z => (hh z).1) (fun z => (hh z).2)
      (d := 0) (by simpa using hd) ht x
    rw [neg_zero,zero_mul,Real.exp_zero,mul_one] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (hB _) (price_nonneg _))
  have he := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hf hD
    (show s ∈ Ici 0 from hs) (show (0:ℝ) ∈ Ici 0 from le_rfl)
  rw [zero_sub,norm_neg,Real.norm_of_nonneg hs] at he
  rw [← Matrix.frobenius_norm_transpose,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,
    Sheet.trans _ (R.positive x),time_sym S R hc hs,shearTime,mul_sub]
  simpa only [f,S.zero] using he

end Front
end Vacuum.Exterior
