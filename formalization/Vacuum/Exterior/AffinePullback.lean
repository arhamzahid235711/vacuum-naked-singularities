module

public import Vacuum.Exterior.SelectedShear
public import Vacuum.Exterior.Outgoing

/-!
Covariance and uniqueness for the focusing equation in affine time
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

open Sheet Vacuum.Exterior.ODE

variable {g G K M N : Screen}

theorem congruence_pos (h : IsUnit K) (hg : g.PosDef) :
    (congruence K g).PosDef := by
  rw [congruence_apply,← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff h).mpr hg

theorem sym_change (K G : Screen) : sym (congruence K G) = congruence K (sym G) := by
  rw [sym,sym,map_smul,map_add,congruence_apply,congruence_apply,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [mul_assoc]

theorem sym_mixed (h : M*K = K*N) (g : Screen) :
    sym (M * congruence K g) = congruence K (sym (N*g)) := by
  rw [← sym_change,congruence_apply,congruence_apply,← mul_assoc,← mul_assoc,h]
  simp only [mul_assoc]

theorem cost_change (h : M*K = K*N) (hk : IsUnit K) (hg : g.PosDef) :
    Sheet.cost M (congruence K g) = Sheet.cost N g := by
  have he : K * g * K.transpose = (1:ℝ) • congruence K g := (one_smul _ _).symm
  rw [Sheet.cost,Sheet.cost,Sheet.shear,Sheet.shear,sym_mixed h]
  exact (energy_action _ (congruence_pos hk hg) hg one_pos he).trans (by simp)

theorem intertwines (hG : G.PosDef) (hg : g.PosDef) (he : G = congruence K g) (H : Screen) :
    congruence K H * G⁻¹ * K = K * (H * g⁻¹) := by
  have he' : K * g * K.transpose = (1:ℝ) • G := he.symm.trans (one_smul _ _).symm
  rw [← mul_assoc K H,congruence_apply,mul_assoc _ K.transpose,mul_assoc (K*H),
    dual_metric hG hg one_pos he',one_smul]

variable {Y C : ℝ} {h : 0 ≤ Y} {U V : ODE.Path Y Screen} {F : ℝ → Screen} {θ : ℝ → ℝ}

theorem transform (hk : IsUnit K) (hv : Equations h V g C F θ)
    (hm : ∀ t ∈ Icc 0 Y, lift h U t * K = K * lift h V t) :
    Equations h U (congruence K g) C (fun t => congruence K (F t)) θ := by
  refine ⟨by rw [hv.start],hv.value,fun t ht => congruence_pos hk (hv.positive t ht),?_,?_⟩
  · intro t ht
    rw [sym_mixed (hm t ht),← map_smul,← map_smul,← map_add]
    exact (congruence K).hasFDerivAt.comp_hasDerivWithinAt _ (hv.metric t ht)
  intro t ht
  rw [cost_change (hm t ht) hk (hv.positive t ht)]
  exact hv.focus t ht


variable {c : Clock} {A B : Front} {H J : ℝ → Two} {p q : ℝ} {x y : Label}

/-- The closed affine interval includes the singular optical edge and
the terminal cut. At the former the matrix uses the constructed stationary
field, not the value of the terminal formula at zero. -/
theorem profile_match (a : c.SmallProfile A H x p) (b : c.SmallProfile B J y q)
    (hg : A.g x = congruence K (B.g y)) (hh : A.h x = congruence K (B.h y))
    (he : ∀ v ∈ Ioc 0 c.a, H v x = congruence K (J v y))
    (t : ℝ) (ht : t ∈ Icc 0 c.length) :
    lift c.length_pos.le (c.M a.frozen x) t * K =
      K * lift c.length_pos.le (c.M b.frozen y) t := by
  let u := c.v t
  have hu := c.inverse_image ht
  have hi : c.y u = t := c.right ht.1
  have h : c.profile a.frozen x ⟨u,hu⟩ = congruence K (c.profile b.frozen y ⟨u,hu⟩) := by
    change Clock.closeProfile A H x u = congruence K (Clock.closeProfile B J y u)
    by_cases hz : u = 0
    · simp [Clock.closeProfile,hz,hh]
    simp only [Clock.closeProfile,ite_eq_right hz]
    exact he u ⟨lt_of_le_of_ne hu.1 (Ne.symm hz),hu.2⟩
  rw [← hi,Clock.M,Clock.M,c.at_y (show u ∈ _ from hu),c.at_y (show u ∈ _ from hu),h]
  exact intertwines a.metric b.metric hg _

theorem cut_match (a : c.SmallProfile A H x p) (b : c.SmallProfile B J y q)
    (hg : A.g x = congruence K (B.g y)) (hh : A.h x = congruence K (B.h y))
    (hc : A.C x = B.C y) (he : ∀ v ∈ Ioc 0 c.a, H v x = congruence K (J v y))
    {v : ℝ} (hv : v ∈ Icc 0 c.a) :
    c.metric a.frozen v x = congruence K (c.metric b.frozen v y) ∧
      c.theta a.frozen v x = c.theta b.frozen v y := by
  have hk : IsUnit K := by
    have h := a.metric.det_pos.ne'
    rw [hg,congruence_apply,Matrix.det_mul,Matrix.det_mul] at h
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  have ht := transform hk b.regime.exists_cut (profile_match a b hg hh he)
  rw [← hg] at ht
  nth_rw 1 [← hc] at ht
  obtain ⟨h₁,h₂⟩ := a.uniqueness _ _ ht (c.image hv)
  exact ⟨h₁.symm,h₂.symm⟩

end Change
end Vacuum.Exterior
