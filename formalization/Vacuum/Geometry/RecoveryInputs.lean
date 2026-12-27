module

public import Vacuum.Geometry.AngularShear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A priori recovery inputs for (10), consisting of (7)–(9) with
an extra derivative of each shape shear in the indicated topology.
The upper bounds are on the actual fields in null coordinates. Only
the two shape shears, and no derivative of a corrected curvature
source, occur among the additional assumptions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter MeasureTheory Set Shell Complex

structure RecoveryNorms (n : ℕ) (M : Lorentz) (E : Tetrad) (ν : Measure Vec)
    (K : Set Vec) (D ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  region : ∀ᵐ x ∂ν, x ∈ K
  volume_le : ν ≤ ENNReal.ofReal D • volume
  curvature : Integrable (curvatureSum n (W M E)) ν
  curvature_le : (∫ x, curvatureSum n (W M E) x ∂ν) ≤ ε^2
  incoming : Integrable (angularSum n (Bm M E)) ν
  incoming_le : (∫ x, angularSum n (Bm M E) x ∂ν) ≤ ε^2
  mixed : ∃ G F, MixedHigh G (ε^2) ∧ MixedLow F (ε^2) ∧ ∀ᵐ x ∂ν,
    LowAt n M E x G F ε ∧ geometrySum n M E x + angularSum n (Cbar M E) x ≤ G x

variable {n : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec} {K : Set Vec}
    {ν : Measure Vec} {D ε : ℝ} {G : Vec → ℝ} {F : ℝ → ℝ → ℝ}

theorem sumSq_cont {f : Scalar} (hf : ContDiffAt ℝ n f x) : ContinuousAt (sumSq n f) x := by
  unfold sumSq
  apply tendsto_finsetSum (f:=fun I y => normSq (iter I f y))
  intro I hi
  exact continuous_normSq.continuousAt.comp
    (iter_reg I hf (n:=0) (by simpa only [zero_add] using (mem_bundle n I).mp hi)).continuousAt

theorem ClassicalAt.derivative_cont (h : ClassicalAt M E n x) :
    ContinuousAt (derivativeInput n M E) x := by
  have ht := h.shears.2.mul h.shears.1
  exact ((sumSq_cont (du_reg ht 0)).add (sumSq_cont (du_reg ht 2))).add
    (sumSq_cont (du_reg ht 3))

theorem LowAt.extra (h : LowAt n M E x G F ε) (hf : MixedLow F (ε^2))
    (hc : geometrySum n M E x + angularSum n (Cbar M E) x ≤ G x) :
    extraCost n M E x ≤ ε^2 * angularSum n (Bm M E) x + mixedField G (enlarged F ε) x := by
  have ha := h.point.annulus
  have h₁ := (mag_anti ha (by norm_num : -(5/6:ℝ) ≤ -(1/3))).trans ha.kernel_le
  have h₂ : 2 * geometrySum n M E x + angularSum n (Cbar M E) x ≤ 2 * G x := by
    linarith only [hc, angularSum_nonneg n (Cbar M E) x]
  have hn := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (geometrySum_nonneg n M E x)) (angularSum_nonneg n (Cbar M E) x)
  have hk := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (kernel_nonneg (x 0))
  have hh := mul_nonneg (geometrySum_nonneg n M E x |>.trans h.high)
    (hf.nonneg (x 1) (x 0))
  have h₃ := mul_le_mul h₁ h₂ hn hk
  have h₄ := mul_le_mul h₃ h.geom (geometrySum_nonneg ..)
    ((mul_nonneg (mag_nonneg ..) hn).trans h₃)
  have h₅ := mul_le_mul_of_nonneg_left h.geom (angularSum_nonneg n (Bm M E) x)
  unfold extraCost mixedField enlarged
  linarith only [h₄,h₅,hh]

def recoveryMajorant (n : ℕ) (M : Lorentz) (E : Tetrad) (G : Vec → ℝ) (F : ℝ → ℝ → ℝ)
    (ε : ℝ) (x : Vec) :=
  ε^2 * (curvatureSum n (W M E) x + angularSum n (Bm M E) x) +
    2 * mixedField G (enlarged F ε) x

theorem LowAt.derivative_source (h : LowAt n M E x G F ε) (hf : MixedLow F (ε^2))
    (hc : geometrySum n M E x + angularSum n (Cbar M E) x ≤ G x) :
    productInput n M E x + extraCost n M E x ≤ recoveryMajorant n M E G F ε x := by
  apply (add_le_add h.products (h.extra hf hc)).trans_eq
  unfold recoveryMajorant
  ring

theorem RecoveryNorms.majorant (h : RecoveryNorms n M E ν K D ε) (hD : 0 ≤ D)
    (hg : MixedHigh G (ε^2)) (hf : MixedLow F (ε^2)) :
    Integrable (recoveryMajorant n M E G F ε) ν ∧
      (∫ x, recoveryMajorant n M E G F ε x ∂ν) ≤
        (2 + 2 * D * (1+4*kernelMass)) * ε^4 := by
  obtain ⟨hm,hh⟩ := mixed_volume h.volume_le hD hg hf.enlarge
  have ht := (h.curvature.add h.incoming).const_mul (ε^2)
  refine ⟨ht.add (hm.const_mul 2),?_⟩
  unfold recoveryMajorant
  simp only [Pi.add_apply] at ht
  rw [integral_add ht (hm.const_mul 2),integral_const_mul,integral_const_mul,
    integral_add h.curvature h.incoming]
  have he := mul_le_mul_of_nonneg_left (add_le_add h.curvature_le h.incoming_le) (sq_nonneg ε)
  linarith only [he,hh]

end Vacuum.Geometry.Spin.Spherical.Calc
