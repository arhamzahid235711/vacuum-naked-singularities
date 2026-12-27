module

public import Vacuum.Geometry.ShellErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Control both row errors by their weighted squares. The proof applies
also to a commuted pair with its own right-hand sides. For actual vacuum
curvature the rows are subsequently filled by the Bianchi calculation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex
open scoped ComplexConjugate

def rowSquare (v : ℝ) (U : Polar) (i : Slot) (a b p q : ℂ) : ℝ :=
  v^2 * (normSq (p-U.Lrow i a b)+normSq (q-U.Nrow i a b))

def rowCost (C : Cutoff) (s v : ℝ) (U : Polar) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) : ℝ :=
  ∑ i, C.k s i * rowSquare v U i (Y i.castSucc) (secondSlot Y P i) (p i) (q i)

theorem work_bound (v : ℝ) (a b p q : ℂ) :
    v * work a b p q ≤ (normSq a+normSq b)/1024 +
      1024*(v^2*(normSq p+normSq q)) := by
  simp [work,normSq_apply]
  nlinarith only [sq_nonneg (a.re-1024*v*p.re),sq_nonneg (a.im-1024*v*p.im),
    sq_nonneg (b.re-1024*v*q.re),sq_nonneg (b.im-1024*v*q.im)]

theorem row_nonneg (v : ℝ) (U : Polar) (i : Slot) (a b p q : ℂ) :
    0 ≤ rowSquare v U i a b p q :=
  mul_nonneg (sq_nonneg _) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem rowCost_nonneg (C : Cutoff) (s v : ℝ) (U : Polar) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) :
    0 ≤ rowCost C s v U Y P p q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (C.k_nonneg _ _) (row_nonneg _ _ _ _ _ _ _)

variable {M : Lorentz} {E : Tetrad} {u v : Vec → ℝ} {x : Vec} {U : Polar} {ε s : ℝ}

theorem Band.work_term (h : Band s) (C : Cutoff) (v : ℝ) (U : Polar)
    (i : Slot) (a b p q : ℂ) :
    v*C.F s i * work a b (p-U.Lrow i a b) (q-U.Nrow i a b) ≤
      C.k s i * pairDensity s a b / 512 + 2048*C.k s i * rowSquare v U i a b p q := by
  have he : v * work a b (p-U.Lrow i a b) (q-U.Nrow i a b) ≤
      pairDensity s a b / 1024 + 1024 * rowSquare v U i a b p q :=
    (work_bound v a b _ _).trans (add_le_add_left
      (div_le_div_of_nonneg_right (h.density_lower a b) (by norm_num)) _)
  have ha := density_nonneg s a b
  have hb := row_nonneg v U i a b p q
  rw [mul_comm v,mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (C.F_nonneg h i)).trans
  apply (mul_le_mul_of_nonneg_right (C.F_upper h i) (by positivity)).trans_eq
  ring

theorem Close.pair_production (e : Close M E u v x U ε) (h : ChartAt M E u v x)
    (he : ε ≤ 1/4096) (C : Cutoff) (i : Slot) (a b p q : ℂ) :
    C.shiftTerm E u x (ratio u v x) i a b +
      C.weights u v x i * pairError M E x U i a b p q ≤
      C.k (ratio u v x) i * pairDensity (ratio u v x) a b / 128 +
      2048*C.k (ratio u v x) i * rowSquare (v x) U i a b p q := by
  have hs := (le_abs_self _).trans (e.shift h C i a b)
  have hf := e.frame_term h C i a b
  have hw := h.band.work_term C (v x) U i a b p q
  have hz := mul_nonneg (C.k_nonneg (ratio u v x) i) (density_nonneg (ratio u v x) a b)
  have hc := mul_le_mul_of_nonneg_right he hz
  unfold pairError Cutoff.weights at *
  linarith only [hs,hf,hw,hz,hc]

theorem Cutoff.sum_dissipation (C : Cutoff) (s : ℝ) (Y : Pack) (P : ℂ) :
    C.dissipation s Y P =
      ∑ i, C.k s i * pairDensity s (Y i.castSucc) (secondSlot Y P i) := by
  simp only [Cutoff.dissipation,vFlux,uFlux,pairDensity,Finset.mul_sum,mul_add,
    Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Close.production (e : Close M E u v x U ε) (h : ChartAt M E u v x)
    (he : ε ≤ 1/4096) (C : Cutoff) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) :
    C.shiftBulk E u x (ratio u v x) Y P +
      residualBulk M E x U (C.weights u v x) Y P p q ≤
      (1/128)*C.dissipation (ratio u v x) Y P +
      2048*rowCost C (ratio u v x) (v x) U Y P p q := by
  rw [C.sum_dissipation]
  unfold Cutoff.shiftBulk residualBulk rowCost
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply (e.pair_production h he C i _ _ _ _).trans_eq
  ring

end Vacuum.Geometry.Spin.Shell
