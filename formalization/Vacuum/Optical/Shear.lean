module

public import Vacuum.Optical.Jet
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Affine integrals of the shear

An L∞ estimate on the compact cylinder controls the weighted quadratic
shear distance with the supremum *outside* the integral. It also gives
a finite unweighted integral with any real exponent p ≥ 1.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

theorem unit_integral {f : ℝ → ℝ} {A : ℝ}
    (m : AEStronglyMeasurable f (volume.restrict (Ioo (0:ℝ) 1)))
    (b : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ f u ∧ f u ≤ A) :
    IntegrableOn f (Ioo 0 1) ∧ (∫ u in Ioo 0 1, f u) ≤ A := by
  have ha : IntegrableOn (fun _ : ℝ => A) (Ioo 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; finiteness)
  have hf := ha.mono' m (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa only [Real.norm_eq_abs,abs_of_nonneg (b u hu).1] using (b u hu).2)
  refine ⟨hf,?_⟩
  have hm := integral_mono_ae hf ha (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using (b u hu).2)
  rw [setIntegral_const,Real.volume_real_Ioo] at hm
  norm_num at hm
  exact hm

namespace Ray
variable {q r : Ray} {u p A : ℝ}

theorem shear_norm (hq : q.Regular) (hr : r.Regular) (hu : u ∈ Ioo (0:ℝ) 1) :
    ‖cutShear q.G (affine u) - cutShear r.G (affine u)‖ =
      (1-u)^2 * ‖q.Y u - r.Y u‖ := by
  rw [hq.shear_eq (affine_pos hu),hr.shear_eq (affine_pos hu),compact_affine hu,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

def energy (q r : Ray) (s : ℝ) := s * ‖cutShear q.G s - cutShear r.G s‖^2

def shearPower (q r : Ray) (p s : ℝ) := ‖cutShear q.G s - cutShear r.G s‖^p


theorem energy_bound (hq : q.Regular) (hr : r.Regular)
    (c : ContinuousOn (fun u => ‖q.Y u - r.Y u‖) (Ioo 0 1))
    (small : ∀ u ∈ Ioo (0:ℝ) 1, ‖q.Y u - r.Y u‖ ≤ A) :
    IntegrableOn (energy q r) (Ioi 0) ∧
    (∫ s in Ioi 0, energy q r s) =
      (∫ u in Ioo 0 1, u*(1-u)*‖q.Y u - r.Y u‖^2) ∧
    (∫ s in Ioi 0, energy q r s) ≤ A^2 := by
  let d := fun u => u*(1-u)*‖q.Y u - r.Y u‖^2
  have hd : ContinuousOn d (Ioo 0 1) :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (c.pow 2)
  obtain ⟨hi,hb⟩ := unit_integral (A := A^2) (hd.aestronglyMeasurable measurableSet_Ioo) (by
    intro u hu
    have ha := hu.1
    have he := sub_pos.mpr hu.2
    have hf : u*(1-u) ≤ 1 := by nlinarith [hu.2]
    dsimp only [d]
    exact ⟨by positivity,(mul_le_of_le_one_left (sq_nonneg _) hf).trans
      (pow_le_pow_left₀ (norm_nonneg _) (small u hu) 2)⟩)
  have hp := pull (f := energy q r) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have he := sub_pos.mpr hu.2
    dsimp only [d,energy]
    rw [shear_norm hq hr hu,affine,jac]
    field_simp) hi
  exact ⟨hp.1,hp.2,hp.2.le.trans hb⟩


theorem power_bound (hq : q.Regular) (hr : r.Regular)
    (c : ContinuousOn (fun u => ‖q.Y u - r.Y u‖) (Ioo 0 1))
    (small : ∀ u ∈ Ioo (0:ℝ) 1, ‖q.Y u - r.Y u‖ ≤ A) (hp : 1 ≤ p) :
    IntegrableOn (shearPower q r p) (Ioi 0) ∧
    (∫ s in Ioi 0, shearPower q r p s) ≤ A^p := by
  let d := fun u => jac u * ((1-u)^2 * ‖q.Y u - r.Y u‖)^p
  have he : ∀ u ∈ Ioo (0:ℝ) 1, 0 < (1-u)^2 :=
    fun _ hu => pow_pos (sub_pos.mpr hu.2) _
  have ha : ContinuousOn (fun u : ℝ => (1-u)^2) (Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_id).pow _
  have hd : ContinuousOn d (Ioo 0 1) :=
    (ha.inv₀ (fun x hx => (he x hx).ne')).mul ((ha.mul c).rpow_const
      (fun _ _ => Or.inr (by linarith)))
  obtain ⟨hi,hb⟩ := unit_integral (A := A^p) (hd.aestronglyMeasurable measurableSet_Ioo) (by
    intro u hu
    have hn := he u hu
    have hv : (1-u)^2 ≤ 1 := by nlinarith [hu.1,hu.2]
    dsimp only [d,jac]
    rw [Real.mul_rpow hn.le (norm_nonneg _),← mul_assoc]
    have hw := Real.rpow_le_rpow_of_exponent_ge hn hv hp
    rw [Real.rpow_one] at hw
    have hh := (inv_mul_le_iff₀ hn).mpr (by simpa only [mul_one] using hw :
      ((1-u)^2)^p ≤ _ * 1)
    exact ⟨by positivity,(mul_le_of_le_one_left (by positivity) hh).trans
      (Real.rpow_le_rpow (norm_nonneg _) (small u hu) (by linarith))⟩)
  have hx := pull (f := shearPower q r p) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [d,shearPower]
    rw [shear_norm hq hr hu]) hi
  exact ⟨hx.1,hx.2.le.trans hb⟩

end Ray
end Vacuum.Optical
