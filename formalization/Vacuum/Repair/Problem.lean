module

public import Vacuum.Repair.LocalLipschitz

/-!
# The determinant-cleared Picard iteration
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair

def correctionSize (m : ℕ) (α d δ : ℝ) := 2 * Newton.cost m d α * δ

def totalSize (m : ℕ) (α d σ δ : ℝ) := σ + 4 * correctionSize m α d δ

def feedback (m : ℕ) (α d M E : ℝ) :=
  Newton.cost m d α * productCost m 0 * M * nonlinearCost m d * E * 4

structure Problem (m : ℕ) (α d a : ℝ) where
  D : Data
  χ : Scalar
  σ : ℝ
  δ : ℝ
  M : ℝ
  weight : 0 < d
  weight_lt : d < 1
  exponent : 0 < α
  exponent_lt : α < 1
  input : Data.Small m α a σ D
  cut : Weighted m α 0 a M χ
  compact : HasCompactSupport χ
  defect : Potential.Bound m α (d+2) a (δ*a^d) (Potential.product χ D.cleared)
  small : totalSize m α d σ δ ≤ 1/100
  contract : feedback m α d M (totalSize m α d σ δ) ≤ 1/2

namespace Problem

variable {m : ℕ} {α d a : ℝ} (P : Problem m α d a)

def R := correctionSize m α d P.δ
def E := totalSize m α d P.σ P.δ
def radius := P.R * a^d

def data (U : Potential) := P.D + Potential.york U
def rhs (U : Potential) :=
  -Potential.product P.χ (P.D.linear + (P.data U).nonlinear)
def advance (U : Potential) := Potential.newton (P.rhs U)
def admissible (U : Potential) := Potential.Bound (m+2) α d a P.radius U

include P in
lemma core : 0 < a := P.input.core

lemma defect_nonneg : 0 ≤ P.δ :=
  nonneg_of_mul_nonneg_left P.defect.nonneg (Real.rpow_pos_of_pos P.core _)

lemma R_nonneg : 0 ≤ P.R :=
  mul_nonneg (mul_nonneg (by norm_num) (Newton.cost_pos _ _ _).le) P.defect_nonneg

lemma radius_nonneg : 0 ≤ P.radius :=
  mul_nonneg P.R_nonneg (Real.rpow_nonneg P.core.le _)

lemma E_nonneg : 0 ≤ P.E := add_nonneg P.input.nonneg (mul_nonneg (by norm_num) P.R_nonneg)

lemma E_small : P.E ≤ 1/100 := P.small

lemma E_one : P.E ≤ 1 := P.E_small.trans (by norm_num)

lemma zero : P.admissible 0 := (Potential.Bound.zero _ _ _ _).mono P.core P.radius_nonneg

lemma compact_rhs (U : Potential) : Potential.Compact (P.rhs U) :=
  (Potential.product_compact P.compact _).neg

@[simp] lemma data_zero : P.data 0 = P.D := by
  rw [data, Potential.york_zero]
  apply Data.ext <;> intro i j <;> simp

lemma rhs_zero : P.rhs 0 = -Potential.product P.χ P.D.cleared := by
  rw [rhs, data_zero]
  rfl

lemma rhs_zero_bound :
    Potential.Bound m α (d+2) a (P.δ*a^d) (P.rhs 0) := by
  rw [P.rhs_zero]
  exact P.defect.neg

variable {P} {U V : Potential} {B : ℝ}

namespace admissible

lemma regular (h : P.admissible U) : Potential.Regular (m+2) U :=
  Potential.Bound.regular h

lemma data_small (h : P.admissible U) : Data.Small m α a P.E (P.data U) := by
  have hi : Potential.Bound (m+2) α d a (P.R*a^d) U := h
  have hh := hi.correction P.core
  rw [← mul_assoc] at hh
  have he : P.data U - Data.flat = (P.D-Data.flat) + Potential.york U := by
    apply Data.ext <;> intro i j <;> simp only [data,Data.met_add, Data.met_sub,
      Data.curv_add, Data.curv_sub] <;> abel
  refine ⟨P.core,P.E_one,?_⟩
  rw [he]
  exact P.input.small.add (hh.core_weaken P.core P.weight.le)

lemma data_diff (h : P.admissible U) (k : P.admissible V)
    (hΔ : Potential.Bound (m+2) α d a B (U-V)) :
    Data.Bound m α d a (4*B) (P.data U - P.data V) := by
  have he : P.data U - P.data V = Potential.york (U-V) := by
    rw [Potential.york_sub (h.regular.lower (by omega)) (k.regular.lower (by omega))]
    apply Data.ext <;> intro i j <;> simp [data]
  rw [he]
  exact hΔ.correction P.core

lemma rhs_diff (h : P.admissible U) (k : P.admissible V)
    (hΔ : Potential.Bound (m+2) α d a B (U-V)) :
    Potential.Bound m α (d+2) a
      (productCost m 0 * P.M * (nonlinearCost m d * P.E * (4*B))) (P.rhs U - P.rhs V) := by
  have H := h.data_small.nonlinear_lip k.data_small P.weight.le (h.data_diff k hΔ)
  rw [rhs, rhs, ← neg_sub', Potential.product_sub, add_sub_add_left_eq_sub]
  exact (H.product P.core P.cut).neg

lemma rhs_bound (h : P.admissible U) :
    Potential.Bound m α (d+2) a
      (productCost m 0 * P.M * (nonlinearCost m d * P.E * (4*P.radius)) +
        P.δ*a^d) (P.rhs U) := by
  have hu : Potential.Bound (m+2) α d a P.radius (U-0) := by rw [sub_zero]; exact h
  have HH := (h.rhs_diff P.zero hu).add P.rhs_zero_bound
  rwa [sub_add_cancel] at HH

end admissible
end Problem
end Vacuum.Repair
