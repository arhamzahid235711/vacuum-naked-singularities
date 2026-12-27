module

public import Vacuum.Geometry.HierarchyCoercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The corrected spacelike flux controls W₀ with the weak power and
all other components without a weight, including W₄. The lower
estimate has no subtraction involving the correction. The only cost
in the upper bound is the unscaled square of the scalar word.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Shell Complex

def faceDensity (s : ℝ) (Y : Pack) := vDensity s Y + normSq (Y 4)

def pairNorm (s : ℝ) (Y : Pack) (P : ℂ) :=
  ∑ i : Slot, rowWeight s i * (normSq (Y i.castSucc) + normSq (secondSlot Y P i))

def unitMass (C : Cutoff) (s : ℝ) (Y : Pack) (P : ℂ) :=
  ∑ i : Slot, C.F s i * (normSq (Y i.castSucc) + normSq (secondSlot Y P i))

variable {s : ℝ} {x : Vec}

theorem face_eq (s : ℝ) (Y : Pack) :
    faceDensity s Y = ∑ r : Fin 5, equationWeight s r.val * normSq (Y r) := by
  simp [Fin.sum_univ_succ,faceDensity,vDensity,equationWeight]
  ring

theorem face_nonneg (s : ℝ) (Y : Pack) : 0 ≤ faceDensity s Y :=
  add_nonneg (vDensity_nonneg s Y) (normSq_nonneg _)

theorem pairNorm_eq (s : ℝ) (Y : Pack) (P : ℂ) :
    pairNorm s Y P = faceDensity s Y + power s * normSq (Y 1) +
      normSq (Y 2-P) + normSq (Y 3) := by
  simp [pairNorm,faceDensity,vDensity,rowWeight,secondSlot,Fin.sum_univ_four]
  ring

theorem pairNorm_bounds (h : Band s) (Y : Pack) (P : ℂ) :
    faceDensity s Y ≤ pairNorm s Y P ∧
      pairNorm s Y P ≤ 3 * faceDensity s Y + 2 * normSq P := by
  have hl := mul_nonneg (Band.pow_nonneg s) (normSq_nonneg (Y 1))
  have hu := mul_le_of_le_one_left (normSq_nonneg (Y 1)) (h.pow_upper.trans h.unit)
  rw [pairNorm_eq]
  constructor
  · linarith only [hl,normSq_nonneg (Y 2-P),normSq_nonneg (Y 3)]
  · unfold faceDensity vDensity
    linarith only [hu,norm_sub (Y 2) P,mul_nonneg (Band.pow_nonneg s) (normSq_nonneg (Y 0)),
      normSq_nonneg (Y 1),normSq_nonneg (Y 3),normSq_nonneg (Y 4)]

theorem F_bounds (C : Cutoff) (h : Band s) (i : Slot) :
    C.μ/2 * rowWeight s i ≤ C.F s i ∧ C.F s i ≤ 6 * rowWeight s i := by
  have hm := C.F_lower h i
  have ht := C.F_upper h i
  by_cases hi : i=0
  · subst i
    simp only [rowWeight,↓reduceIte]
    have hg : C.μ * power s ≤ C.k s 0 := C.gain h
    constructor <;> linarith only [hm,ht,hg,C.k₀_le h,C.k_nonneg s 0,Band.pow_nonneg s]
  · rw [rowWeight,ite_eq_right hi]
    constructor <;> linarith only [hm,ht,C.size.2,(C.k_bounds h hi).1,(C.k_bounds h hi).2]

theorem unitMass_bounds (C : Cutoff) (h : Band s) (Y : Pack) (P : ℂ) :
    C.μ/2 * faceDensity s Y ≤ unitMass C s Y P ∧
      unitMass C s Y P ≤ 18 * (faceDensity s Y + normSq P) := by
  have hp := pairNorm_bounds h Y P
  have hn (i : Slot) := add_nonneg (normSq_nonneg (Y i.castSucc))
    (normSq_nonneg (secondSlot Y P i))
  constructor
  · apply (mul_le_mul_of_nonneg_left hp.1 (div_nonneg C.size.1.le (by norm_num))).trans
    rw [pairNorm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (F_bounds C h i).1 (hn i)
  · have he : unitMass C s Y P ≤ 6 * pairNorm s Y P := by
      rw [pairNorm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (F_bounds C h i).2 (hn i)
    linarith only [he,hp.2,normSq_nonneg P]

theorem pairMass_eq (J : List Mode) (C : Cutoff) (M : Lorentz) (E : Tetrad) (x : Vec) :
    pairMass J C M E x =
      x 1 * unitMass C (x 0/x 1) (curvatureWord J M E x) (correctionWord J M E x) := by
  simp only [pairMass,unitMass,Cutoff.weights,Finset.mul_sum,mul_assoc,ratio,coord_apply]
  rfl

end Vacuum.Geometry.Spin.Spherical.Calc
