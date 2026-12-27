module

public import Vacuum.Geometry.InsertedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
All orders of the physical weighted estimate, at a point off u=0.
The right hand side consists of explicit conormal sums over physical
algebraic sources, frame defects, curvature, and the correction P.
Neither a commuted equation nor a bound on its errors is a hypothesis.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

def physicalCost (n : ℕ) (B : ℝ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  rowSum n (source M E) x + Defect.cost n (velocity E,W M E) x +
    correctionCost n B (correction M E) x

def wordCurrent (J : List Mode) (C : Cutoff) (M : Lorentz) (E : Tetrad) :=
  weighted E (C.weights (coord 0) (coord 1)) (curvatureWord J M E) (correctionWord J M E)

def wordDensity (J : List Mode) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  density (x 0/x 1) (curvatureWord J M E x)

variable {K : Set Vec} {x : Vec} {M : Lorentz} {E : Tetrad} {δ B : ℝ} {J : List Mode}

theorem physicalCost_nonneg (n : ℕ) (B : ℝ) (M : Lorentz) (E : Tetrad) (h : Annular x) :
    0 ≤ physicalCost n B M E x :=
  add_nonneg (add_nonneg (rowSum_nonneg ..) (Defect.cost_nonneg _ _ h))
    (correctionCost_nonneg _ _ _ h)

theorem ClassicalAt.pairs (h : ClassicalAt M E J.length x)
    (he : SmallGeometry M E (coord 0) (coord 1) x (polar x) δ) (hh : δ ≤ 1/16384)
    (C : Cutoff) :
    M.divergence (wordCurrent J C M E) x + C.μ/256 * wordDensity J M E x ≤
      6144*(singular (x 0/x 1) * normSq (correctionWord J M E x) +
        x 1^2 * rowEnergy (x 0/x 1)
          (rowDifference E (curvatureWord J M E) (correctionWord J M E) x)) := by
  have hc := h.chart h.off
  rw [← forcing_identity]
  exact hc.damped_pairs h.annulus.radius_id (he.close hc h.optical) (by linarith) C
    (differentiableAt_pi.mp h.curvature_diff) h.correction_diff _ _
    (fun _ => rfl) (fun _ => rfl)

theorem commuted_shell (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {δ B : ℝ},
      x ∈ K → ClassicalAt M E J.length x →
      SmallGeometry M E (coord 0) (coord 1) x (polar x) δ →
      δ ≤ 1/16384 → δ ≤ B → AngularBound E x B →
      ∀ C : Cutoff,
      M.divergence (wordCurrent J C M E) x + C.μ/256 * wordDensity J M E x ≤
        D * physicalCost J.length B M E x := by
  obtain ⟨A,hA,ha⟩ := row_estimate J hc hk
  obtain ⟨R,hR,hr⟩ := Defect.estimate J hc hk
  obtain ⟨T,hT,ht⟩ := correction_estimate J hc hk
  refine ⟨6144*(16*(A+R)+T),by positivity,?_⟩
  intro M E x δ B hx h he hh hb hf C
  apply (h.pairs he hh C).trans
  rw [h.corrected_commuted,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs := ha (source M E) x hx h.source_reg h.annulus.scale h.annulus.band
  have hd := hr (velocity E,W M E) x hx h.data h.annulus
  have hp := ht (correction M E) x hx h.P_reg h.annulus (h.chart h.off) he hb hf
  have hz := rowEnergy_four (x 0/x 1) (Lie.transported (words J) (source M E) x)
    (Repair.error J (correction M E) x) (Defect.error J (velocity E,W M E) x)
    (inserted E (correctionWord J M E) x)
  have hv (F : Lie.Rows) :
      x 1^2 * rowEnergy (x 0/x 1) F ≤ 4 * rowEnergy (x 0/x 1) F :=
    mul_le_mul_of_nonneg_right h.annulus.v_bound (rowEnergy_nonneg ..)
  have hv₁ := hv (Lie.transported (words J) (source M E) x)
  have hv₂ := hv (Defect.error J (velocity E,W M E) x)
  have su := rowSum_nonneg J.length (source M E) x
  have du := Defect.cost_nonneg J.length (velocity E,W M E) h.annulus
  have pu := correctionCost_nonneg J.length B (correction M E) h.annulus
  unfold physicalCost correctionWord
  unfold correctionWord at hz
  linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (x 1)),hv₁,hv₂,hs,hd,hp,
    mul_nonneg hA du,mul_nonneg hR su,mul_nonneg hA pu,mul_nonneg hR pu,
    mul_nonneg hT su,mul_nonneg hT du]

end Vacuum.Geometry.Spin.Spherical.Calc
