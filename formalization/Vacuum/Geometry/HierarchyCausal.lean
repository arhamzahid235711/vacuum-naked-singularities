module

public import Vacuum.Geometry.HierarchyIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Future causality of the full hierarchy in the physical metric,
including the null front and zeros of the fields. Also prove the
exact comparison of tilted spacelike fluxes with the weighted
component mass under a quantified timelike margin.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Shell Complex

variable {M : Lorentz} {E : Tetrad} {x : Vec}

def pairMass (J : List Mode) (C : Cutoff) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  let Y := curvatureWord J M E
  let P := correctionWord J M E
  ∑ i, C.weights (coord 0) (coord 1) x i *
    (normSq (left Y i x) + normSq (right Y P i x))

def hierarchyMass (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  ∑ I ∈ through n, pairMass (modes I) C M E x

theorem clock_nonneg (h : NormalizedAt M E x) (C : Cutoff) (i : Slot) :
    0 ≤ C.weights (coord 0) (coord 1) x i := by
  by_cases hx : x 0 = 0
  · rw [C.front_weights (show coord 0 x = 0 from hx)]
    fin_cases i <;> simp <;> linarith [h.scale]
  · exact mul_nonneg (h.chart hx).positive.le (C.F_nonneg (h.chart hx).band i)

theorem hierarchy_lower (h : NormalizedAt M E x) (C : Cutoff) (n : ℕ)
    (τ : Covec) (c : ℝ)
    (hn : c ≤ τ (E 0 x)) (hl : c ≤ τ (E 1 x))
    (hc : τ (E 2 x)^2 + τ (E 3 x)^2 ≤ (τ (E 0 x)-c) * (τ (E 1 x)-c)) :
    c * hierarchyMass n C M E x ≤ τ (hierarchy n C M E x) := by
  simp only [hierarchyMass,hierarchy,pairMass,wordCurrent,weighted,Finset.mul_sum,map_sum,
    map_smul,smul_eq_mul]
  apply Finset.sum_le_sum
  intro I _
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (current_lower _ _ E x τ c hn hl hc) (clock_nonneg h C i)

theorem hierarchy_upper (h : NormalizedAt M E x) (C : Cutoff) (n : ℕ)
    (τ : Covec) (c : ℝ)
    (hn : τ (E 0 x) ≤ c) (hl : τ (E 1 x) ≤ c)
    (hc : τ (E 2 x)^2 + τ (E 3 x)^2 ≤ (c-τ (E 0 x)) * (c-τ (E 1 x))) :
    τ (hierarchy n C M E x) ≤ c * hierarchyMass n C M E x := by
  simp only [hierarchyMass,hierarchy,pairMass,wordCurrent,weighted,Finset.mul_sum,map_sum,
    map_smul,smul_eq_mul]
  apply Finset.sum_le_sum
  intro I _
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (current_upper _ _ E x τ c hn hl hc) (clock_nonneg h C i)

theorem hierarchy_test (h : NormalizedAt M E x) (C : Cutoff) (n : ℕ) (f g : Scalar) :
    M.g x (pairCurrent E f g x) (hierarchy n C M E x) ≤ 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.here.current_pairings f g
  have he := hierarchy_lower h C n (-(M.g x (pairCurrent E f g x))) 0
  have hn (τ : Covec) (a : Vec) : (-τ) a = -τ a := rfl
  simp only [hn,h₀,h₁,h₂,h₃,neg_sq,sub_zero,zero_mul] at he
  have hl : 0 ≤ -(-2 * normSq (f x)) := by linarith [normSq_nonneg (f x)]
  have hr : 0 ≤ -(-2 * normSq (g x)) := by linarith [normSq_nonneg (g x)]
  have hh := he hl hr (by rw [side_square]; exact le_of_eq (by ring))
  exact neg_nonneg.mp hh

theorem hierarchy_future (h : NormalizedAt M E x) (C : Cutoff) (n : ℕ) :
    M.g x (hierarchy n C M E x) (hierarchy n C M E x) ≤ 0 ∧
    M.g x (hierarchy n C M E x) (E 0 x + E 1 x) ≤ 0 := by
  have he (v : Vec) (hf : ∀ f g, M.g x (pairCurrent E f g x) v ≤ 0) :
      M.g x (hierarchy n C M E x) v ≤ 0 := by
    rw [M.g_symm h.here.inside]
    simp only [hierarchy,wordCurrent,weighted,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_nonpos
    intro I _
    apply Finset.sum_nonpos
    intro i _
    rw [M.g_symm h.here.inside v]
    exact mul_nonpos_of_nonneg_of_nonpos (clock_nonneg h C i) (hf _ _)
  refine ⟨he _ (hierarchy_test h C n),he _ ?_⟩
  intro f g
  rw [h.here.current_future]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

end Vacuum.Geometry.Spin.Spherical.Calc
