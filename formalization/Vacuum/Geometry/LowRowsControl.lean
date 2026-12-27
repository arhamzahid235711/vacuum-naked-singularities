module

public import Vacuum.Geometry.LowRowsFields
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The complete normal transport error estimate at low orders. The
right slot in pair one here is W₂−P, whose normal derivative has
no W₀. The angular variation of the physical drift costs one word.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Round Filter Set Shell Complex

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {i : Slot}

abbrev second (M : Lorentz) (E : Tetrad) (i : Slot) := right (W M E) (correction M E) i

theorem low_second (n : ℕ) (hi : i ≠ 0) :
    Control n (fun s : Site (n+1) => normal (second s.M s.E i)) Site.rowRate := by
  have ha := (light_control (n+1) i.castSucc (by simpa)).row_bar
  have hb := (model_second (n+1) hi).less (Nat.le_succ n)
  have hc := (nonlinear_second (n+1) hi).less (Nat.le_succ n)
  apply ((ha.add hb).add hc).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.fixed,
    s.fields.metric.eventually (Inputs.finite _)] with y hy hf hm
  have he := (hy.physical_pairs s.fields.vacuum (hm.of_le (by simp)) i).2
  rw [principalN,hf] at he
  rw [← N_deviation hy]
  change barMD s.E y (left (W s.M s.E) i) + _ + _ =
    D (axis 0) (right (W s.M s.E) (correction s.M s.E) i) y
  rw [← he]
  ring

theorem second_estimate (k : ℕ) (hi : i ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {A : ℝ},
      ClassicalAt M E (k+1) x → x ∈ RatioBand.full →
      geometrySum (k+1) M E x ≤ A → A ≤ 1 →
      weightedSum k (5/6) (normal (second M E i)) x ≤ C * (lighter (k+1) (W M E) x + A^2) := by
  obtain ⟨C,hC,he⟩ := (low_second k hi).estimate (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨C*2,by positivity,?_⟩
  intro M E x A h hx hg ha
  let s : Site (k+1) := ⟨M,E,x,h,(geometrySum_mono (low_le _) _ _ _).trans (hg.trans ha)⟩
  apply (mul_le_mul_of_nonneg_left (he s hx) (mag_nonneg (5/6) x)).trans
  rw [mul_left_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  exact (s.weighted_row (hg.trans ha)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (s.geom_nonneg _) hg _)) (by norm_num))

end Vacuum.Geometry.Spin.Spherical.Calc
