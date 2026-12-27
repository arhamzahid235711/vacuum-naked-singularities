module

public import Vacuum.Geometry.PrimitivePowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The same-side averaging step. It replaces an unavailable boundary
value at the singular cut by a volume norm on the outer half of
the same ray. The top mixed estimate uses the integral of these
pointwise majorants, then takes a supremum in the affine variable.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Primitive

open MeasureTheory Set Filter Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a b R t : ℝ} {f g : ℝ → V}

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem split_square (u v : V) : ‖u‖^2 ≤ 2*‖u-v‖^2 + 2*‖v‖^2 := by
  have h : ‖u‖ ≤ ‖u-v‖ + ‖v‖ := by simpa using norm_add_le (u-v) v
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖u-v‖-‖v‖)]

theorem small_power (ht : 0 ≤ t) (ha : t ≤ 2) : t^(1/3:ℝ) ≤ 2 :=
  (rpow_le_rpow ht ha (by norm_num : (0:ℝ) ≤ 1/3)).trans
    ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq
      (rpow_one _))

theorem compare_power (hb : 0 ≤ b) (ht : 0 ≤ t) (h : t ≤ 2*b) :
    t^(1/3:ℝ) ≤ 2 * b^(1/3:ℝ) := by
  apply (rpow_le_rpow ht h (by norm_num : (0:ℝ) ≤ 1/3)).trans
  rw [Real.mul_rpow (by norm_num) hb]
  exact mul_le_mul_of_nonneg_right (small_power (by norm_num) le_rfl) (rpow_nonneg hb _)

theorem average {A B : ℝ} {q : ℝ → ℝ} (hR : 0 < R)
    (hi : IntegrableOn q (Icc 0 R)) (hn : ∀ x ∈ Icc 0 R, 0 ≤ q x)
    (h : ∀ b ∈ Icc (R/2) R, A ≤ B + 4 * q b) :
    A ≤ B + (8/R) * (∫ b in Icc 0 R, q b) := by
  have hs : Icc (R/2) R ⊆ Icc 0 R := Icc_subset_Icc (by linarith) le_rfl
  have ht := hi.mono_set hs
  have hconst : IntegrableOn (fun _ => B) (Icc (R/2) R) := integrableOn_const
  have ha : (∫ _ in Icc (R/2) R, A) ≤ ∫ b in Icc (R/2) R, B + 4 * q b :=
    setIntegral_mono_on integrableOn_const
      (hconst.add (ht.const_mul _)) measurableSet_Icc h
  have hk : (∫ b in Icc (R/2) R, q b) ≤ ∫ b in Icc 0 R, q b :=
    setIntegral_mono_set hi
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hy => hn _ hy)
      (Eventually.of_forall fun _ hy => hs hy)
  rw [setIntegral_const,integral_add integrableOn_const (ht.const_mul _),setIntegral_const,
    integral_const_mul,Real.volume_real_Icc_of_le (by linarith : R/2 ≤ R),
    smul_eq_mul,smul_eq_mul] at ha
  apply le_of_mul_le_mul_left _ hR
  rw [mul_add,← mul_assoc R (8/R),mul_div_cancel₀ _ hR.ne']
  linarith only [ha,hk]

namespace Curve

variable (h : Curve R f g)
include h

theorem incoming_difference (hr : 0 < R) (ht : t ∈ Icc 0 R) (hb : b ∈ Icc (R/2) R)
    (he : IntegrableOn (energy (4/3) g) (Icc 0 R)) :
    t^(1/3:ℝ) * ‖f t-f b‖^2 ≤ 6 * total R (4/3) g := by
  have hh := total_nonneg R (4/3) g
  rcases ht.1.eq_or_lt with hz|hp
  · rw [← hz,Real.zero_rpow (by norm_num),zero_mul]
    linarith
  rcases le_total t b with htb|hbt
  · rw [norm_sub_rev]
    linarith only [hh,h.incoming hp htb hb.2 he]
  have hh' : 0 < b := by linarith [hb.1]
  have ha := compare_power hh'.le ht.1 (by linarith [ht.2,hb.1] : t ≤ 2*b)
  apply (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
  linarith only [h.incoming hh' hbt ht.2 he]

theorem incoming_average (hr : 0 < R) (hu : R ≤ 2) (ht : t ∈ Icc 0 R)
    (hf : IntegrableOn (fun y => ‖f y‖^2) (Icc 0 R))
    (he : IntegrableOn (energy (4/3) g) (Icc 0 R)) :
    t^(1/3:ℝ) * ‖f t‖^2 ≤
      12 * total R (4/3) g + (8/R) * (∫ b in Icc 0 R, ‖f b‖^2) := by
  apply average hr hf (fun _ _ => sq_nonneg _)
  intro b hb
  have hd := h.incoming_difference hr ht hb he
  have hw := mul_le_mul_of_nonneg_right (small_power ht.1 (ht.2.trans hu)) (sq_nonneg ‖f b‖)
  have hh := mul_le_mul_of_nonneg_left (split_square (f t) (f b))
    (rpow_nonneg ht.1 (1/3:ℝ))
  linarith only [hd,hw,hh]

end Curve
end Vacuum.Geometry.Primitive
