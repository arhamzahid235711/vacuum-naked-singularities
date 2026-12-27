module

public import Vacuum.Geometry.JetVanishing
public import Vacuum.Geometry.FrontExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform weighted connection estimates at launch. This includes
the singular |u/v|^(-3/4) multiplier on the L-acceleration. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.OffFront

open Calc Filter Set Complex Round
open scoped Topology ContDiff

variable {n m : ℕ} {F : Lorentz → Tetrad → Scalar} {σ : ℝ}

theorem weight_jump (h : Close (Trial.base n) (m+1) (fun p => F p.M p.E) (fun _ _ => 0))
    (hv : Vanishing F) (hσ : -1 ≤ σ) :
    Priced (base n) (fun p => sumSq m (fun x => Calc.radial σ x * F p.M p.E x) p.x) := by
  obtain ⟨A,hA,ha⟩ := jump h hv
  obtain ⟨B,hB,hb⟩ := weighted_product m σ broad_compact broad_patch
  refine ⟨B*(4*A),by positivity,?_⟩
  intro p
  let hp := p.trial p.here
  have hg := h.first hp
  have hu : |p.x 0|^2 ≤ 4 * mag 2 p.x := by
    rw [sq_abs,sq]
    simpa only [U,normSq_ofReal] using p.annular.U_le
  have hw : mag (σ+σ) p.x * |p.x 0|^2 ≤ 4 := by
    apply (mul_le_mul (mag_anti p.annular (show -(2:ℝ) ≤ σ+σ by linarith))
      hu (sq_nonneg _) (mag_nonneg ..)).trans
    rw [mul_left_comm,mag_cancel p.annular,mul_one]
  apply (hb _ _ hp.compact_mem p.annular (hg.of_le (Nat.cast_le.mpr (Nat.le_succ m)))).trans
  change _ ≤ B*(4*A)*p.e^2
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  apply (mul_le_mul_of_nonneg_left (ha p) (mag_nonneg (σ+σ) p.x)).trans
  calc
    _ = (mag (σ+σ) p.x * |p.x 0|^2) * (A*p.e^2) := by ring
    _ ≤ 4 * (A*p.e^2) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

theorem weight_positive (h : Close (Trial.base n) m (fun p => F p.M p.E) (fun _ _ => 0))
    (hσ : 0 ≤ σ) :
    Priced (base n) (fun p => sumSq m (fun x => Calc.radial σ x * F p.M p.E x) p.x) := by
  obtain ⟨B,hB,hb⟩ := weighted_product m σ broad_compact broad_patch
  have ht := transfer (G:=fun M E x => sumSq m (F M E) x) (h.price Trial.compact_mem)
  apply (ht.scale hB).mono
  intro p
  let hp := p.trial p.here
  have hw : mag (σ+σ) p.x ≤ 1 := by
    simpa only [mag_zero] using mag_anti p.annular (add_nonneg hσ hσ)
  exact (hb _ _ hp.compact_mem p.annular (h.first hp)).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sumSq_nonneg ..) hw) hB)

theorem scaled (hm : m+2 ≤ n) (i : Entry) :
    Priced (base n) (fun p => sumSq m (scaledField p.M p.E i) p.x) := by
  by_cases hi : i = .CL
  · subst i
    exact weight_jump (F:=fun M E => connectionField M E .CL)
      (Trial.connection hm .CL) (fun h => h.C_zero)
      (show -1 ≤ Entry.CL.exponent by norm_num [Entry.exponent])
  apply weight_positive (F:=fun M E => connectionField M E i)
    (Trial.connection (by omega) i)
  cases i <;> first | contradiction | norm_num [Entry.exponent]

end Vacuum.Geometry.Spin.Spherical.Launch.OffFront
