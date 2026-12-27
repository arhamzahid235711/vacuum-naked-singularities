module

public import Vacuum.Geometry.ShellNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The radial portion of (G14). The normal derivative in pair zero
can be paid with |u/v|^{4/3} on the squared norm. The conormal
derivative of P carries the stronger factor |u/v|².
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

variable {x : Vec} {n k : ℕ}

theorem iter_U_cases (I : List Slot) : iter I U = U ∨ iter I U = fun _ => 0 := by
  induction I with
  | nil => exact Or.inl rfl
  | cons i I ih =>
    rw [iter]
    rcases ih with he|he
    · rw [he]
      by_cases hi : i=0
      · exact Or.inl (funext fun x => (du_U i x).trans (ite_eq_left hi))
      · exact Or.inr (funext fun x => (du_U i x).trans (ite_eq_right hi))
    · right
      rw [he]
      funext x
      simp [du,D]

theorem Annular.U_le (hx : Annular x) : normSq (U x) ≤ 4 * mag 2 x := by
  have ht := hx.scale
  have hh : x 1 ^ 2 ≤ 4 := by nlinarith [ht.1,ht.2]
  have he := mul_le_mul_of_nonneg_right hh (sq_nonneg (x 0 / x 1))
  have hv := hx.inside.2.ne'
  rw [U,normSq_ofReal,mag,Real.rpow_two,sq_abs]
  refine le_trans (le_of_eq ?_) he
  field_simp

theorem U_control (n k : ℕ) :
    Control k (fun _ : Site n => U) (fun s => mag 2 s.x) := by
  refine ⟨fun _ => U_reg _ _,fun _ => mag_nonneg ..,fun _ _ => ?_⟩
  refine ⟨(bundle k).card * 4, by positivity, fun s _ => ?_⟩
  have hh (I : List Slot) (_ : I ∈ bundle k) :
      normSq (iter I U s.x) ≤ 4 * mag 2 s.x := by
    rcases iter_U_cases I with he|he
    · rw [he]
      exact s.annular.U_le
    · rw [he,map_zero]
      exact mul_nonneg (by norm_num) (mag_nonneg ..)
  apply (Finset.sum_le_sum hh).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem demand_conormal (n : ℕ) :
    Control n (fun s : Site n => du 0 (correction s.M s.E)) (fun s => s.products) := by
  have hn : Control n _ _ := normal_demand n
  apply ((U_control n n).multiply hn).mono (b:=fun s => s.products) _ |>.eq
  · intro s y
    exact normal_u _ _
  · intro s
    rw [← mul_assoc,← mag_add s.annular]
    exact mul_le_of_le_one_left s.products_nonneg
      ((mag_anti s.annular (by norm_num : (0:ℝ) ≤ 2 + -(4/3))).trans (mag_zero _).le)

end Vacuum.Geometry.Spin.Spherical.Calc
