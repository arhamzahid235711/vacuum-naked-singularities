module

public import Vacuum.Geometry.RoundBounds
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exhaustion by Euclidean squares of the chart of the punctured sphere.
For a current of size at most A times the conformal factor the total
oriented boundary flux is at most 16 A / R in absolute value. This
justifies removal of the pole in the Hodge calculation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set Filter MeasureTheory
open scoped Topology

def corner (R : ℝ) : Point := fun _ => R

def square (R : ℝ) : Set Point := Icc (corner (-R)) (corner R)

def face (R : ℝ) : Set (Fin 1 → ℝ) := Icc (fun _ => -R) (fun _ => R)

def boundary (X : Point → Point) (R : ℝ) (i : Fin 2) (t : ℝ) :=
  ∫ y in face R, X (i.insertNth (α:=fun _ => ℝ) t y) i

variable {X : Point → Point} {R A : ℝ}

theorem corner_le (h : 0 ≤ R) : corner (-R) ≤ corner R := fun _ => neg_le_self h

theorem square_mono : Monotone square := by
  intro a b h
  exact Icc_subset_Icc (fun _ => neg_le_neg h) (fun _ => h)

theorem square_univ : (⋃ R : ℝ, square R) = univ := by
  apply eq_univ_of_forall
  intro z
  have h (i : Fin 2) := norm_le_pi_norm z i
  simp only [Real.norm_eq_abs,abs_le] at h
  exact mem_iUnion.mpr ⟨‖z‖,fun i => (h i).1,fun i => (h i).2⟩

theorem face_measure (h : 0 ≤ R) : volume.real (face R) = 2*R := by
  unfold face Measure.real
  rw [Real.volume_Icc_pi_toReal (fun _ => neg_le_self h)]
  simp [two_mul]

theorem scale_face (i : Fin 2) {z : Point} (h : 0 < R) (he : z i ^ 2 = R ^ 2) :
    scale z ≤ 2 / R ^ 2 := by
  have hh : R ^ 2 ≤ 2 * weight z := by
    unfold weight
    fin_cases i
    · change z 0 ^ 2 = _ at he
      linarith [sq_nonneg (z 1)]
    · change z 1 ^ 2 = _ at he
      linarith [sq_nonneg (z 0)]
  have hp := weight_pos z
  unfold scale
  field_simp
  linarith

theorem boundary_bound (h : 0 < R) (hA : 0 ≤ A) (hX : ∀ i z, |X z i| ≤ A*scale z)
    (i : Fin 2) {t : ℝ} (ht : t^2 = R^2) :
    |boundary X R i t| ≤ 4*A/R := by
  rw [← Real.norm_eq_abs,boundary]
  have hu : volume (face R) < ⊤ := isCompact_Icc.measure_lt_top
  apply (norm_setIntegral_le_of_norm_le_const (C:=A*(2/R^2)) hu ?_).trans_eq
  · rw [face_measure h.le]
    field_simp
    ring
  intro y _
  rw [Real.norm_eq_abs]
  apply (hX _ _).trans
  exact mul_le_mul_of_nonneg_left (scale_face i h (by simp [ht])) hA

theorem square_gauss (h : 0 ≤ R) (hd : Differentiable ℝ X)
    (hi : Integrable (div X) volume) :
    (∫ z in square R, div X z) = ∑ i : Fin 2, (boundary X R i R - boundary X R i (-R)) :=
  integral_divergence_of_hasFDerivAt_off_countable (n:=1) _ _ (corner_le h) X
    (fderiv ℝ X) ∅ countable_empty hd.continuous.continuousOn
    (fun z _ => (hd z).hasFDerivAt) hi.integrableOn

theorem boundary_vanishes (hA : 0 ≤ A) (hX : ∀ i z, |X z i| ≤ A*scale z)
    (hd : Differentiable ℝ X) (hi : Integrable (div X) volume) :
    (∫ z, div X z) = 0 := by
  have he := tendsto_setIntegral_of_monotone (s:=square) (fun _ => measurableSet_Icc) square_mono
    (hi.integrableOn (s:=⋃ R, square R))
  rw [square_univ,setIntegral_univ] at he
  apply tendsto_nhds_unique he
  have hh : Tendsto (fun R : ℝ => 16*A/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [Real.norm_eq_abs,square_gauss hR.le hd hi,Fin.sum_univ_two]
  have hb (i : Fin 2) : |boundary X R i R - boundary X R i (-R)| ≤ 4*A/R + 4*A/R :=
    (abs_sub ..).trans (add_le_add (boundary_bound hR hA hX i rfl)
      (boundary_bound hR hA hX i (neg_sq _)))
  exact ((abs_add_le ..).trans (add_le_add (hb 0) (hb 1))).trans_eq (by ring)

end Vacuum.Geometry.Spin.Spherical.Round
