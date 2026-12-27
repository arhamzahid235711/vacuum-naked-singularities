module

public import Vacuum.Geometry.FrontDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuine moving-cut flux on two stereographic charts. The cutoff
vanishes on the boundary of the enlarged chart. It dominates the
ordinary unweighted integral on the inner unit square. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Set MeasureTheory Complex
open scoped Topology

def cutoff (z : Point) := (4 - z 0 ^ 2) * (4 - z 1 ^ 2)

def velocity (E : Tetrad) (v : ℝ) (z : Point) := angles (E 1 (place 0 v z))

def density (p : ℕ) (F : Scalar) (v : ℝ) (z : Point) :=
  cutoff z * weighted p F (place 0 v z)

def drift (E : Tetrad) (v : ℝ) (z : Point) := cutoff z • velocity E v z

def flux (p : ℕ) (E : Tetrad) (F : Scalar) (v : ℝ) (z : Point) :=
  weighted p F (place 0 v z) • drift E v z

def rate (p : ℕ) (F : Scalar) (v : ℝ) (z : Point) :=
  cutoff z * D (axis 1) (weighted p F) (place 0 v z)

variable {p : ℕ} {E : Tetrad} {F : Scalar} {x : Vec} {v : ℝ} {z : Point}

theorem cutoff_range (hz : z ∈ square 2) : 0 ≤ cutoff z ∧ cutoff z ≤ 16 := by
  have hb (i : Fin 2) : 0 ≤ 4 - z i ^ 2 ∧ 4 - z i ^ 2 ≤ 4 := by
    have hl : -2 ≤ z i := hz.1 i
    have hu : z i ≤ 2 := hz.2 i
    constructor <;> nlinarith
  exact ⟨mul_nonneg (hb _).1 (hb _).1, (mul_le_mul (hb _).2 (hb _).2
    (hb _).1 (by norm_num)).trans_eq (by norm_num)⟩

theorem cutoff_lower (hz : z ∈ disk) : 9 ≤ cutoff z := by
  have hb (i : Fin 2) : 3 ≤ 4 - z i ^ 2 := by
    have hl : -1 ≤ z i := hz.1 i
    have hu : z i ≤ 1 := hz.2 i
    nlinarith
  exact (show (9:ℝ) = 3 * 3 by norm_num).trans_le
    (mul_le_mul (hb _) (hb _) (by norm_num) ((by norm_num : (0:ℝ) ≤ 3).trans (hb _)))

theorem cutoff_boundary (i : Fin 2) {t : ℝ} (ht : t ^ 2 = 4)
    (a : Fin 1 → ℝ) : cutoff (i.insertNth (α:=fun _ => ℝ) t a) = 0 := by
  fin_cases i <;> simp [cutoff,ht]

theorem cutoff_reg (z : Point) : ContDiffAt ℝ 1 cutoff z := by
  unfold cutoff
  fun_prop

theorem drift_reg (he : ContDiffAt ℝ 1 (E 1) (place 0 v z)) :
    ContDiffAt ℝ 1 (drift E v) z := by
  exact (cutoff_reg z).smul (angles.contDiff.contDiffAt.comp _
    (he.comp z (place_regular 0 v z 1)))

theorem flux_reg (p : ℕ) (he : ContDiffAt ℝ 1 (E 1) (place 0 v z))
    (hf : ContDiffAt ℝ 1 F (place 0 v z)) :
    ContDiffAt ℝ 1 (flux p E F v) z := by
  exact ((weighted_reg p hf).comp z (place_regular 0 v z 1)).smul (drift_reg he)

theorem div_smul {G : Point → ℝ} {X : Point → Point}
    (hg : DifferentiableAt ℝ G z) (hx : DifferentiableAt ℝ X z) :
    div (fun y => G y • X y) z = G z * div X z + D (X z) G z := by
  have ht : X z = X z 0 • dir 0 + X z 1 • dir 1 := by
    ext i
    fin_cases i <;> simp [dir]
  have hd : D (X z) G z = X z 0 * D (dir 0) G z + X z 1 * D (dir 1) G z := by
    conv => lhs; rw [ht]
    simp [D]
  simp only [div, Fin.sum_univ_two, D_smul _ hg hx, Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,hd]
  ring

theorem transport (p : ℕ) (he : ContDiffAt ℝ 1 (E 1) (place 0 v z))
    (hf : ContDiffAt ℝ 1 F (place 0 v z)) (hu : E 1 (place 0 v z) 0 = 0)
    (hv : E 1 (place 0 v z) 1 = 1) :
    rate p F v z + div (flux p E F v) z =
      cutoff z * D (E 1 (place 0 v z)) (weighted p F) (place 0 v z) +
        div (drift E v) z * weighted p F (place 0 v z) := by
  have hw := (weighted_reg p hf).differentiableAt one_ne_zero
  have hp := (place_deriv 0 v z).differentiableAt
  have ht : E 1 (place 0 v z) = axis 1 + inject (velocity E v z) := by
    ext i
    simp only [place] at hu hv
    fin_cases i <;> simp [axis,inject,velocity,place,hu,hv]; all_goals rfl
  change _ + div (fun y => (weighted p F ∘ place 0 v) y • drift E v y) z = _
  rw [div_smul (hw.comp z hp) ((drift_reg he).differentiableAt one_ne_zero),
    D_comp _ hw hp,place_d,ht]
  change _ + (_ + D (injection (cutoff z • velocity E v z)) _ _) = _
  rw [map_smul]
  simp only [rate,D,map_smul,map_add,smul_eq_mul,Function.comp_apply]
  change _ + (_ + _ * fderiv ℝ _ _ (inject _)) = _
  ring

theorem boundary_zero (p : ℕ) (E : Tetrad) (F : Scalar) (v : ℝ) (i : Fin 2)
    {t : ℝ} (ht : t ^ 2 = 4) : boundary (flux p E F v) 2 i t = 0 := by
  simp [boundary,flux,drift,cutoff_boundary i ht]

end Vacuum.Geometry.Spin.Spherical.Round.Front
