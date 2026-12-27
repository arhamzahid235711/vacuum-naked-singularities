module

public import Vacuum.Geometry.RowAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The inserted pair retains no unweighted normal derivative and no
longitudinal L derivative of P. In particular the constant in the
estimate is independent of all the physical data.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

variable {K : Set Vec} {x : Vec}

theorem Annular.radius_id (h : Annular x) : (x 1-x 0)*(polar x).ρ = 1 := by
  change radius x*(1/radius x) = 1
  exact mul_one_div_cancel (radius_pos h.inside.1).ne'

theorem Annular.radius_bound (h : Annular x) : (x 1*(polar x).ρ)^2 ≤ 4 := by
  have hp : 0 < x 1 := zero_lt_one.trans_le h.scale.1
  have hs := (div_le_iff₀ hp).mp ((le_abs_self _).trans h.band.upper)
  have hr := radius_pos h.inside.1
  have hb : x 1 * (polar x).ρ ≤ 2 := by
    change x 1 * (1/radius x) ≤ 2
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hr]
    unfold radius
    linarith
  have ht : 0 ≤ x 1 * (polar x).ρ := mul_nonneg hp.le (div_nonneg zero_le_one hr.le)
  nlinarith

theorem Annular.v_bound (h : Annular x) : x 1^2 ≤ 4 := by
  nlinarith [h.scale.1,h.scale.2]

theorem inserted_estimate (E : Tetrad) (P : Scalar) (h : Annular x) :
    x 1^2 * rowEnergy (x 0/x 1) (inserted E P x) ≤
      x 1^2 * normSq (mD E x P) + 36 * (singular (x 0/x 1) * normSq (P x)) := by
  have he : rowEnergy (x 0/x 1) (inserted E P x) =
      normSq (mD E x P) + 9 * ((polar x).ρ)^2 * normSq (P x) := by
    simp [rowEnergy,inserted,rowWeight,Fin.sum_univ_four,normSq_mul,normSq_ofReal]
    ring_nf
    exact Or.inl trivial
  rw [he,mul_add]
  apply add_le_add le_rfl
  have hh := mul_le_mul_of_nonneg_right h.radius_bound (normSq_nonneg (P x))
  have hs := le_mul_of_one_le_left (normSq_nonneg (P x)) h.band.strong
  linarith only [hh,hs]

/-- All three costs of the scalar correction, including the norm
penalty already present in the model current. -/
def correctionCost (n : ℕ) (B : ℝ) (P : Scalar) (x : Vec) :=
  Repair.scalarCost n P x + B^2 * Repair.derivativeCost n P x

theorem correctionCost_nonneg (n : ℕ) (B : ℝ) (P : Scalar) (h : Annular x) :
    0 ≤ correctionCost n B P x :=
  add_nonneg (Repair.scalarCost_nonneg _ _ h)
    (mul_nonneg (sq_nonneg B) (Repair.derivativeCost_nonneg ..))

theorem correction_estimate (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P x, x ∈ K → Repair.test J.length P x → Annular x →
      ∀ {M : Lorentz} {E : Tetrad} {δ B : ℝ},
        ChartAt M E (coord 0) (coord 1) x →
        SmallGeometry M E (coord 0) (coord 1) x (polar x) δ →
        δ ≤ B → AngularBound E x B →
        singular (x 0/x 1) * normSq (scalarWord J P x) +
          4*x 1^2 * (rowEnergy (x 0/x 1) (Repair.error J P x) +
            rowEnergy (x 0/x 1) (inserted E (scalarWord J P) x)) ≤
          C * correctionCost J.length B P x := by
  obtain ⟨C,hC,hc₁⟩ := Repair.scalar_estimate J hc hk
  obtain ⟨A,hA,ha⟩ := Repair.error_estimate J hc hk
  obtain ⟨D,hD,hd⟩ := Repair.m_budget J hc hk
  refine ⟨145*C+16*A+4*D,by positivity,?_⟩
  intro P x hx hr h M E δ B hm he hh hb
  have hs := hc₁ P x hx hr h
  have hl := ha P x hx hr h
  have hv := mul_le_mul_of_nonneg_right h.v_bound
    (rowEnergy_nonneg (x 0/x 1) (Repair.error J P x))
  have hm' := hd P x hx hr hm he hh hb
  have hi := inserted_estimate E (scalarWord J P) h
  have ho := Repair.scalarCost_nonneg J.length P h
  have hu := mul_nonneg (sq_nonneg B) (Repair.derivativeCost_nonneg J.length P x)
  unfold correctionCost
  linarith only [hs,hl,hv,hm',hi,mul_nonneg hD ho,mul_nonneg hC hu,mul_nonneg hA hu]

end Vacuum.Geometry.Spin.Spherical.Calc
