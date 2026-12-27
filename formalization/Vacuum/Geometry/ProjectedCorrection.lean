module

public import Vacuum.Geometry.ShellVacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The projected derivative mP costs the two angular derivatives and the
conormal derivative u∂ᵤP. In particular no ordinary derivative across
u=0 is used in the production estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

/-- Coordinate order (u,v,y¹,y²). -/
def conormalSquare (P : Vec → ℂ) (x : Vec) :=
  (x 0)^2*normSq (D (axis 0) P x) + normSq (D (axis 2) P x) + normSq (D (axis 3) P x)

theorem conormal_nonneg (P : Vec → ℂ) (x : Vec) : 0 ≤ conormalSquare P x :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
    (normSq_nonneg _)) (normSq_nonneg _)

/-- Angular coefficients of v·eᵢ in one chart. -/
def AngularBound (E : Tetrad) (x : Vec) (K : ℝ) : Prop :=
  ∀ i, Horizontal i → ∀ j, Horizontal j → |x 1 * E i x j| ≤ K

variable {M : Lorentz} {E : Tetrad} {x a : Vec} {U : Polar} {δ K : ℝ}

theorem projected_norm (P : Vec → ℂ) (ht : a 1 = 0)
    (hc : |x 1*a 0| ≤ K*|x 0|) (h₂ : |x 1*a 2| ≤ K) (h₃ : |x 1*a 3| ≤ K) :
    x 1 ^ 2 * normSq (D a P x) ≤ 4*K^2 * conormalSquare P x := by
  have e : D a P x = (a 0:ℂ) * D (axis 0) P x + (a 2:ℂ) * D (axis 2) P x +
      (a 3:ℂ) * D (axis 3) P x := by
    conv_lhs => rw [← vec_expand a]
    simp [D,Fin.sum_univ_four,ht,real_smul]
  have he (b c d : ℂ) :
      normSq (b+c+d) ≤ 4*(normSq b+normSq c+normSq d) := by
    linarith only [norm_add b c,norm_add (b+c) d,normSq_nonneg d]
  rw [e]
  apply (mul_le_mul_of_nonneg_left (he _ _ _) (sq_nonneg _)).trans
  have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have h₃' := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  simp only [sq_abs,mul_pow] at hc' h₂' h₃'
  simp only [normSq_mul,normSq_ofReal,conormalSquare]
  linarith only [mul_le_mul_of_nonneg_right hc' (normSq_nonneg (D (axis 0) P x)),
    mul_le_mul_of_nonneg_right h₂' (normSq_nonneg (D (axis 2) P x)),
    mul_le_mul_of_nonneg_right h₃' (normSq_nonneg (D (axis 3) P x))]

theorem ChartAt.m_bound (h : ChartAt M E (coord 0) (coord 1) x)
    (e : SmallGeometry M E (coord 0) (coord 1) x U δ)
    (hk : δ ≤ K) (ha : AngularBound E x K) (P : Vec → ℂ) :
    x 1 ^ 2 * normSq (mD E x P) ≤ 16*K^2 * conormalSquare P x := by
  have hp : 0 < x 1 := h.positive
  have hi (i : Slot) (he : Horizontal i) :
      x 1 ^ 2 * normSq (D (E i x) P x) ≤ 4*K^2 * conormalSquare P x := by
    have hd (j : Slot) : D (E i x) (coord j) x = E i x j := by simp [D]
    have hv := h.v_normal i
    rw [hd] at hv
    have ht : E i x 1 = 0 := by
      rw [hv]
      rcases he with rfl|rfl <;> simp [normalGram]
    have hu : |D (E i x) (coord 0) x| ≤ δ*|x 0/x 1| := by
      rcases he with rfl|rfl
      · exact e.first
      · exact e.second
    rw [hd,abs_div,abs_of_pos hp] at hu
    have hb := mul_le_mul_of_nonneg_left hu hp.le
    rw [mul_left_comm, mul_div_cancel₀ _ hp.ne'] at hb
    apply projected_norm P ht _ (ha i he 2 (Or.inl rfl)) (ha i he 3 (Or.inr rfl))
    rw [abs_mul,abs_of_pos hp]
    exact hb.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  unfold mD
  apply (mul_le_mul_of_nonneg_left (norm_add _ _) (sq_nonneg _)).trans
  rw [normSq_mul,normSq_I,one_mul]
  linarith only [hi 2 (Or.inl rfl),hi 3 (Or.inr rfl)]

/-- Direct form of the order-zero shell estimate in coordinates
for the physical spacetime with its measured Weyl components. -/
theorem ChartAt.conormal_estimate (h : ChartAt M E (coord 0) (coord 1) x)
    (ho : OpticalAt M E x) (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hr : (x 1-x 0)*U.ρ=1) (e : Small M E (coord 0) (coord 1) x U δ)
    (C : Cutoff) (hd : SmallEnough C δ) (hk : δ ≤ K) (ha : AngularBound E x K) :
    M.divergence (fun y => physicalCurrent M E y (C.weights (coord 0) (coord 1))) x +
        (C.μ/512)*density (x 0/x 1) (W M E x) ≤
      131072*(sourceBound δ (x 1) (x 0/x 1) +
        16*K^2*conormalSquare (correction M E) x) := by
  apply (h.vacuum_estimate ho hv h₃ hr e C hd).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (h.m_bound e.toSmallGeometry hk ha _)) (by norm_num)

end Vacuum.Geometry.Spin.Shell
