module

public import Vacuum.Exterior.Generator

/-!
# Congruence representation of transport on the two tensor slots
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

def congruence (V : Screen) : End Screen :=
  ((ContinuousLinearMap.mul ℝ Screen).flip V.transpose).comp
    (ContinuousLinearMap.mul ℝ Screen V)

theorem congruence_apply (V H : Screen) :
    congruence V H = V * H * V.transpose := rfl

theorem congruence_one : congruence 1 = 1 := by
  ext1 H
  rw [congruence_apply,Matrix.transpose_one,mul_one,one_mul]
  rfl

theorem congruence_deriv {V : ℝ → Screen} {m : Screen} {t : ℝ}
    (hv : HasDerivWithinAt V (V t * m) (Ici 0) t) :
    HasDerivWithinAt (fun s => congruence (V s))
      ((congruence (V t)).comp (slots m)) (Ici 0) t := by
  have ht := Sheet.transpose.hasFDerivAt.comp_hasDerivWithinAt t hv
  let L := ContinuousLinearMap.mul ℝ Screen
  have hd := (L.flip.hasFDerivAt.comp_hasDerivWithinAt t ht).clm_comp
    (L.hasFDerivAt.comp_hasDerivWithinAt t hv)
  convert! hd using 1
  ext1 H
  change V t * (m * H + H * m.transpose) * (V t).transpose =
    V t * H * (V t * m).transpose + V t * m * H * (V t).transpose
  simp only [Matrix.transpose_mul,mul_add,add_mul,mul_assoc]
  rw [add_comm]

variable {A : Front} {κ : ℝ} (S : A.Push κ)


theorem linear_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → End E} (hc : ContinuousOn F (Ici 0))
    {u v : ℝ → E} (hi : u 0 = v 0) (hu : Evolves (fun t => F t) u)
    (hv : Evolves (fun t => F t) v) {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self))
  exact (hu.segment t).unique (hv.segment t) (mapsTo_univ _ _) (mapsTo_univ _ _)
    (K := K.toNNReal) (fun s hs => ((F s).lipschitzWith.weaken
      (NNReal.coe_le_coe.mp ((hK s hs).trans (Real.le_coe_toNNReal _)))).lipschitzOnWith)
    hi ⟨ht,le_rfl⟩

theorem tensor_action (hs : Continuous (A.spin κ)) (x : Label) :
    ∃ V : ℝ → Screen, V 0 = 1 ∧
      ∀ t : ℝ, 0 ≤ t → congruence (V t) = S.P t x := by
  have hc : ContinuousOn (fun t => S.x t x) (Ici 0) :=
    fun t ht => (S.path x t ht).continuousWithinAt
  let B := fun t => A.spin κ (S.x t x)
  have hb : ContinuousOn B (Ici 0) := hs.comp_continuousOn hc
  let R := (ContinuousLinearMap.mul ℝ Screen).flip
  obtain ⟨V,hi,hV⟩ := Forward.linear (fun t => R (B t))
    (R.continuous.comp_continuousOn hb) 1
  refine ⟨V,hi,?_⟩
  let T := (ContinuousLinearMap.compL ℝ Screen Screen Screen).flip
  let F := fun t => T (tensorMap (B t))
  have hf : ContinuousOn F (Ici 0) := T.continuous.comp_continuousOn
    (tensorMap.continuous.comp_continuousOn hb)
  have hu : Evolves (fun t => F t) (fun t => congruence (V t)) :=
    fun t ht => congruence_deriv (m := B t) (hV t ht)
  intro t ht
  apply linear_eq hf _ hu (S.action x) ht
  rw [hi,congruence_one,S.initial]

theorem transport_sym (hs : Continuous (A.spin κ)) {F : Two}
    (hF : ∀ y, (F y).transpose = F y) {t : ℝ} (ht : 0 ≤ t) (x : Label) :
    (S.apply F t x).transpose = S.apply F t x := by
  obtain ⟨V,_,hV⟩ := tensor_action S hs x
  rw [Travel.apply,← hV t ht,congruence_apply,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,hF,mul_assoc]


def rate (x : Label) (t : ℝ) := A.σ κ (S.x (max t 0) x)
def weight (x : Label) (t : ℝ) := Real.exp (∫ s in (0:ℝ)..t, rate S x s)

theorem rate_cont (hσ : Continuous (A.σ κ)) (x : Label) :
    Continuous (rate S x) := by
  have hc : ContinuousOn (fun t => S.x t x) (Ici 0) :=
    fun t ht => (S.path x t ht).continuousWithinAt
  exact hσ.comp (hc.comp_continuous (continuous_id.max continuous_const)
    (fun _ => le_max_right _ _))

theorem weight_deriv (hσ : Continuous (A.σ κ)) (x : Label) (t : ℝ) :
    HasDerivAt (weight S x) (weight S x t * rate S x t) t := by
  have hc := rate_cont S hσ x
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp

theorem weight_bound (hσ : Continuous (A.σ κ)) {d : ℝ}
    (hd : ∀ z, A.σ κ z ≤ -d) (x : Label) {t : ℝ} (ht : 0 ≤ t) :
    weight S x t ≤ Real.exp (-d*t) := by
  apply Real.exp_le_exp.mpr
  exact (intervalIntegral.integral_mono_on ht ((rate_cont S hσ x).intervalIntegrable _ _)
    intervalIntegrable_const (fun _ _ => hd _)).trans_eq (by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm])


theorem metric_action (hg : ∀ z, (A.g z).PosDef) (hd : Differentiable ℝ A.g)
    (hσ : Continuous (A.σ κ)) (x : Label) {t : ℝ} (ht : 0 ≤ t) :
    S.apply A.g t x = weight S x t • A.g x := by
  let F : ℝ → End Screen := fun s => rate S x s • ContinuousLinearMap.id ℝ Screen
  have he : ContinuousOn F (Ici 0) :=
    ((rate_cont S hσ x).smul continuous_const).continuousOn
  have hu : Evolves (fun s => F s) (fun s => S.apply A.g s x) := by
    intro r hr
    have ha := S.time_deriv hd hr x
    rw [Travel.apply,A.metric_generator κ hg (hd _),map_smul] at ha
    change HasDerivWithinAt _ (rate S x r • S.apply A.g r x) _ _
    rwa [rate,max_eq_left hr]
  have hv : Evolves (fun s => F s) (fun s => weight S x s • A.g x) := by
    intro r hr
    change HasDerivWithinAt _ (rate S x r • weight S x r • A.g x) _ _
    rw [smul_smul,mul_comm]
    exact (weight_deriv S hσ x r).hasDerivWithinAt.smul_const _
  exact linear_eq he (by simp [weight,S.zero]) hu hv ht

end Front
end Vacuum.Exterior
