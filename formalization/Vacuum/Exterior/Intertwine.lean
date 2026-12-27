module

public import Vacuum.Exterior.CovariantDrift

/-!
Covariance of finite-time tensor propagation, including its two moving slots
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Change
open Vacuum.Exterior.Angular Front Forward

/-- Differentiation of a pullback with moving matrix and *fixed* tensor. -/
def variation (K W : Screen) : End Screen :=
  let L := ContinuousLinearMap.mul ℝ Screen
  (L.flip W.transpose).comp (L K) + (L.flip K.transpose).comp (L W)

theorem variation_value (K W H : Screen) :
    variation K W H = K * H * W.transpose + W * H * K.transpose := rfl

theorem variation_deriv {V : ℝ → Screen} {t : ℝ} {W : Screen}
    (hv : HasDerivWithinAt V W (Ici 0) t) :
    HasDerivWithinAt (fun s => congruence (V s)) (variation (V t) W) (Ici 0) t := by
  let L := ContinuousLinearMap.mul ℝ Screen
  have ht := Sheet.transpose.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hd := (L.flip.hasFDerivAt.comp_hasDerivWithinAt t ht).clm_comp
    (L.hasFDerivAt.comp_hasDerivWithinAt t hv)
  convert! hd using 1



theorem slot_identity {K W a b : Screen} (he : a*K + W = K*b) :
    (slots a).comp (congruence K) + variation K W = (congruence K).comp (slots b) := by
  ext1 H
  change slots a (congruence K H) + variation K W H = congruence K (slots b H)
  rw [variation_value,slots_val,slots_val,
    congruence_apply,congruence_apply]
  have ht := congrArg Matrix.transpose he
  rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul] at ht
  simp only [mul_add, add_mul,mul_assoc]
  rw [← mul_assoc K b,← he,← ht]
  simp only [mul_add, add_mul,mul_assoc]
  abel

variable {A B : Front} {κ : ℝ} {φ : One} {x : Label}
  (S : A.Push κ) (T : B.Push κ)

theorem path_eq (hb : ContDiff ℝ 1 B.b)
    (hp : ∀ t, 0 ≤ t → Patch φ A B (S.x t x)) {t : ℝ} (ht : 0 ≤ t) :
    φ (S.x t x) = T.x t (φ x) := by
  have hh : Evolves (fun _ => B.b) (fun r => φ (S.x r x)) := by
    intro r hr
    have h := hp r hr
    change HasDerivWithinAt _ (B.b (φ (S.x r x))) _ _
    rw [← h.b.self_of_nhds]
    exact (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt r
      (S.path x r hr)
  exact Evolves.unique hb hh (T.path (φ x)) (by rw [S.start,T.start]) ht

theorem intertwine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V J a b : ℝ → End E} (hc : ContinuousOn b (Ici 0))
    (hu : Evolves (fun r (P : End E) => P.comp (a r)) U)
    (hv : Evolves (fun r (P : End E) => P.comp (b r)) V)
    (hi : U 0 = 1) (hi' : V 0 = 1)
    (hj : ∀ r, 0 ≤ r → ∃ W, HasDerivWithinAt J W (Ici 0) r ∧
      (a r).comp (J r) + W = (J r).comp (b r))
    {t : ℝ} (ht : 0 ≤ t) : (U t).comp (J t) = (J 0).comp (V t) := by
  let R := (ContinuousLinearMap.compL ℝ E E E).flip
  let F := fun r => R (b r)
  let K := ContinuousLinearMap.compL ℝ E E E (J 0)
  have hz : Evolves (fun r => F r) (fun r => K (V r)) := fun r hr =>
    K.hasFDerivAt.comp_hasDerivWithinAt r (hv r hr)
  have hy : Evolves (fun r => F r) (fun r => (U r).comp (J r)) := by
    intro r hr
    obtain ⟨W,hd,he⟩ := hj r hr
    change HasDerivWithinAt _ ((U r).comp ((J r).comp (b r))) (Ici 0) r
    rw [← he,ContinuousLinearMap.comp_add]
    exact (hu r hr).clm_comp hd
  apply linear_eq (R.continuous.comp_continuousOn hc) _ hy hz ht
  rw [hi,hi']
  rfl

theorem lift_eq (hA : ∀ y, (A.g y).PosDef) (hB : ∀ y, (B.g y).PosDef)
    (hb : ContDiff ℝ 1 B.b) (ho : Continuous (B.operator κ))
    (hp : ∀ t, 0 ≤ t → Patch φ A B (S.x t x)) {t : ℝ} (ht : 0 ≤ t) :
    (S.P t x).comp (congruence (jac φ (S.x t x))) =
      (congruence (jac φ x)).comp (T.P t (φ x)) := by

  have hc : ContinuousOn (fun r => B.operator κ (T.x r (φ x))) (Ici 0) :=
    ho.comp_continuousOn (show ContinuousOn (fun r => T.x r (φ x)) (Ici 0) from
        fun r hr => (T.path _ r hr).continuousWithinAt)
  let V := fun r => jac φ (S.x r x)
  have he : congruence (jac φ x) = congruence (V 0) := by simp only [V,S.start]
  rw [he]
  apply intertwine (J := fun r => congruence (V r)) hc (S.action x)
    (T.action (φ x)) (S.initial x) (T.initial _) _ ht
  intro r hr
  have h := hp r hr
  have hk := (jac_smooth (n := 1) h.smooth).differentiableAt (by simp)
  have hder := hk.hasFDerivAt.comp_hasDerivWithinAt r (S.path x r hr)
  have hd : HasDerivWithinAt V (D (A.b (S.x r x)) (jac φ) (S.x r x)) (Ici 0) r := hder
  have hi := slot_identity (h.spin_eq hA hB κ)
  rw [path_eq S T hb hp hr] at hi
  exact ⟨_,variation_deriv hd,hi⟩

theorem apply_eq (hA : ∀ y, (A.g y).PosDef) (hB : ∀ y, (B.g y).PosDef)
    (hb : ContDiff ℝ 1 B.b) (ho : Continuous (B.operator κ))
    (hp : ∀ t, 0 ≤ t → Patch φ A B (S.x t x))
    {f g : Two} (hf : ∀ t, 0 ≤ t → f (S.x t x) =
      congruence (jac φ (S.x t x)) (g (φ (S.x t x)))) {t : ℝ} (ht : 0 ≤ t) :
    S.apply f t x = congruence (jac φ x) (T.apply g t (φ x)) := by
  rw [Travel.apply,Travel.apply,hf t ht,path_eq S T hb hp ht]
  exact DFunLike.congr_fun (lift_eq S T hA hB hb ho hp ht) _

end Change
end Vacuum.Exterior
