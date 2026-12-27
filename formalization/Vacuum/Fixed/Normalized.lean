module

public import Vacuum.Fixed.AngularCutoff
public import Vacuum.Fixed.ProjectedEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One amplitude for the projected pair

The norm of the fixed pair is taken at a separate order s. A single
constant 0 < d ≤ 1 normalizes the sum of the two norms. The formula
then uses ε = d ε_SR in both rows and in the twist itself. The
choice of s does not restrict the (possibly higher) angular order k.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed.Zonal

/-- Both rows at the same scalar order. The mean of the first
round curl is identically zero. -/
def seedLow (l : ℕ) (z : Coeff) := roundA z - high (l/2+1) (roundA z)
def seedHigh (l : ℕ) (z : Coeff) := high (l/2+1) (roundB z)

theorem seedLow_apply (l : ℕ) (z : Coeff) (i : ℕ) :
    seedLow l z i = if 2 ≤ 2*i ∧ 2*i ≤ l then roundA z i else 0 := by
  cases i with
  | zero =>
    change roundA z 0 - high _ _ 0 = _
    simp [roundA,high_apply]
  | succ i =>
    change roundA z (i+1) - high _ _ (i+1) = _
    rw [high_apply]
    split_ifs <;> first | omega | simp

theorem seedHigh_apply (l : ℕ) (z : Coeff) (i : ℕ) :
    seedHigh l z i = if l < 2*i then roundB z i else 0 := by
  rw [seedHigh,high_apply]
  split_ifs <;> first | rfl | omega

theorem seedLow_smul (l : ℕ) (z : Coeff) (ε : ℝ) :
    seedLow l (ε • z) = ε • seedLow l z := by
  apply lp.ext
  funext i
  change _ = ε * seedLow l z i
  rw [seedLow_apply,seedLow_apply]
  split
  · cases i with
    | zero => simp [roundA]
    | succ i => simp only [roundA,addMeanZero_succ,map_smul]; rfl
  rw [mul_zero]

theorem seedHigh_smul (l : ℕ) (z : Coeff) (ε : ℝ) :
    seedHigh l (ε • z) = ε • seedHigh l z := by
  apply lp.ext
  funext i
  change _ = ε * seedHigh l z i
  rw [seedHigh_apply,seedHigh_apply,roundB_smul]
  split
  · rfl
  rw [mul_zero]

theorem pair_scale_exists (l : ℕ) (z : Coeff) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ‖seedLow l (d • z)‖ + ‖seedHigh l (d • z)‖ ≤ 1 := by
  let M := ‖seedLow l z‖ + ‖seedHigh l z‖
  have hp : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq : 0 < 1+M := by positivity
  refine ⟨(1+M)⁻¹,inv_pos.mpr hq,inv_le_one_of_one_le₀ (by linarith),?_⟩
  rw [seedLow_smul,seedHigh_smul,norm_smul,norm_smul,← mul_add,
    Real.norm_of_nonneg (inv_pos.mpr hq).le]
  change _ * M ≤ 1
  rw [inv_mul_le_iff₀ hq]
  linarith

/-- Existence of the arrays and the common normalizing scalar,
with nonzero low and high rows whenever l ≥ 2. -/
theorem Cutoff.normalized {a : ℝ → ℝ} (h : Cutoff a) (k s l : ℕ) (hl : 2 ≤ l) :
    ∃ (z w : Coeff) (d : ℝ), Target k z (seed a) ∧ Target s w (seed a) ∧
      0 < d ∧ d ≤ 1 ∧ ‖seedLow l (d • w)‖ + ‖seedHigh l (d • w)‖ ≤ 1 ∧
      seedLow l (d • w) ≠ 0 ∧ seedHigh l (d • w) ≠ 0 ∧
      ∀ ε : ℝ, Target k ((d*ε) • z) ((seed a).scale (d*ε)) ∧
        seedLow l ((d*ε) • w) = ε • seedLow l (d • w) ∧
        seedHigh l ((d*ε) • w) = ε • seedHigh l (d • w) := by
  obtain ⟨z,hz⟩ := h.target k
  obtain ⟨w,hw⟩ := h.target s
  obtain ⟨d,hd,hd',hb⟩ := pair_scale_exists l w
  refine ⟨z,w,d,hz,hw,hd,hd',hb,?_,?_,?_⟩
  · rw [seedLow_smul]
    apply smul_ne_zero hd.ne'
    intro he
    have hf : seedLow l w 1 = 0 := by rw [he]; rfl
    rw [seedLow_apply,ite_eq_left (by omega),roundA,addMeanZero_succ,lower_apply,lower_apply]
      at hf
    have hg := (freq_pos (0+1)).ne'
    exact (mul_ne_zero (inv_ne_zero hg) (mul_ne_zero (inv_ne_zero hg) (h.negative_entry hw).ne)) hf
  · rw [seedHigh_smul]
    exact smul_ne_zero hd.ne' (h.high_target hw (l/2))
  intro ε
  refine ⟨hz.scale _,?_,?_⟩
  · rw [mul_comm d ε,mul_smul,seedLow_smul]
  rw [mul_comm d ε,mul_smul,seedHigh_smul]

end Vacuum.Fixed.Zonal
