module

public import Vacuum.Geometry.RowSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Entry-by-entry consequences of the MS-2d exponents. In particular
the pregeodesic defect C_L coupled to W₀ must carry its own weight,
whereas a weak incoming coefficient coupled to W₁ needs the pair-0
weight.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

def buffer (s : ℝ) (Y : Pack) (P : ℂ) := density s Y + singular s*normSq P

variable {s : ℝ}

theorem buffer_ge (s : ℝ) (Y : Pack) (P : ℂ) : density s Y ≤ buffer s Y P :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (normSq_nonneg P))

theorem Band.density_any (h : Band s) (Y : Pack) {i : Fin 5} (hi : 1 ≤ i) :
    normSq (Y i) ≤ density s Y := by
  by_cases hn : i=1
  · subst i; exact density1 s Y
  exact (le_mul_of_one_le_left (normSq_nonneg _) h.strong).trans
    (density_high s Y (show 2 ≤ i by omega))

theorem Band.power_singular (h : Band s) : power s * singular s ≤ 1 :=
  (mul_le_mul_of_nonneg_right h.pow_upper (by linarith [h.strong])).trans h.weak

namespace RowSize

variable {d : Deviations} {A : ℝ} (r : RowSize d A s)
include r

theorem nonneg : 0 ≤ A := (normSq_nonneg _).trans r.AL

theorem weak_nonneg : 0 ≤ A * singular s :=
  mul_nonneg r.nonneg (Real.rpow_nonneg (abs_nonneg _) _)

theorem bounded_CL (h : Band s) : normSq d.CL ≤ A :=
  r.CL.trans (mul_le_of_le_one_right r.nonneg (h.pow_upper.trans h.unit))

variable (Y : Pack) (P : ℂ)

theorem weighted_extreme {z : ℂ} (hz : normSq z ≤ 64*A) :
    power s * normSq (z * Y 0) ≤ 64*A * buffer s Y P := by
  rw [normSq_mul,mul_left_comm]
  exact mul_le_mul hz ((density0 _ _).trans (buffer_ge _ _ _))
    (mul_nonneg (Band.pow_nonneg _) (normSq_nonneg _)) (by linarith [r.nonneg])

theorem weighted_first (h : Band s) {z : ℂ} (hz : normSq z ≤ 64*(A*singular s)) :
    power s * normSq (z * Y 1) ≤ 64*A * buffer s Y P := by
  have hn := r.nonneg
  have he : power s * normSq z ≤ 64*A := by
    have hd := mul_le_mul_of_nonneg_left hz (Band.pow_nonneg s)
    have ht := mul_le_mul_of_nonneg_left h.power_singular (by linarith : 0 ≤ 64*A)
    linarith only [hd,ht]
  rw [normSq_mul,← mul_assoc]
  exact mul_le_mul he ((density1 _ _).trans (buffer_ge _ _ _))
    (normSq_nonneg _) (by linarith)

theorem extreme {z : ℂ} (hz : normSq z ≤ 64*(A*power s)) :
    normSq (z * Y 0) ≤ 64*A * buffer s Y P := by
  rw [normSq_mul]
  have ht := mul_le_mul_of_nonneg_right hz (normSq_nonneg (Y 0))
  have hd := mul_le_mul_of_nonneg_left ((density0 s Y).trans (buffer_ge s Y P))
    (by linarith [r.nonneg] : 0 ≤ 64*A)
  linarith only [ht,hd]

theorem ordinary (h : Band s) {z : ℂ} (hz : normSq z ≤ 64*A) {i : Fin 5} (hi : 1 ≤ i) :
    normSq (z * Y i) ≤ 64*A * buffer s Y P := by
  rw [normSq_mul]
  exact mul_le_mul hz ((h.density_any _ hi).trans (buffer_ge _ _ _))
    (normSq_nonneg _) (by linarith [r.nonneg])

theorem weak {z : ℂ} (hz : normSq z ≤ 64*(A*singular s)) {i : Fin 5} (hi : 2 ≤ i) :
    normSq (z * Y i) ≤ 64*A * buffer s Y P := by
  rw [normSq_mul]
  have ht := mul_le_mul_of_nonneg_right hz (normSq_nonneg (Y i))
  have hd := mul_le_mul_of_nonneg_left ((density_high s Y hi).trans (buffer_ge s Y P))
    (by linarith [r.nonneg] : 0 ≤ 64*A)
  linarith only [ht,hd]

theorem corrected {z : ℂ} (hz : normSq z ≤ 32*(A*singular s)) :
    normSq (z * (Y 2-P)) ≤ 64*A * buffer s Y P := by
  have he := mul_le_mul_of_nonneg_left (norm_sub (Y 2) P)
    (show 0 ≤ singular s from Real.rpow_nonneg (abs_nonneg _) _)
  have hb : singular s*normSq (Y 2-P) ≤ 2*buffer s Y P := by
    unfold buffer
    linarith only [he,density_high s Y (show (2:Fin 5) ≤ 2 by decide)]
  have hc := mul_le_mul_of_nonneg_left hb r.nonneg
  rw [normSq_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right hz (normSq_nonneg (Y 2-P))]

theorem weighted_weak (h : Band s) {z : ℂ} (hz : normSq z ≤ 64*(A*singular s))
    {i : Fin 5} (hi : 2 ≤ i) :
    power s * normSq (z * Y i) ≤ 64*A * buffer s Y P :=
  (mul_le_of_le_one_left (normSq_nonneg _) (h.pow_upper.trans h.unit)).trans
    (r.weak Y P hz hi)

end RowSize
end Vacuum.Geometry.Spin.Shell
