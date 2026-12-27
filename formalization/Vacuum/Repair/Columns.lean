module

public import Vacuum.Repair.EnergyCone

/-!
# Coordinate calculus on spacetime columns and principal matrices
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

abbrev Column (ι : Type*) := ι → Spacetime
abbrev Coefficients (ι : Type*) := Index → ι → ι → Spacetime
abbrev Principal (ι : Type*) := Index → ι → ι → ℝ

variable {ι : Type*} [Fintype ι] {z : Event}

def evaluate (Y : Column ι) (z : Event) : State ι := fun i => Y i z

def coefficientsAt (A : Coefficients ι) (z : Event) : Principal ι := fun k i j => A k i j z

def total (u : State ι) := ∑ i, u i * u i

def moment (A : Principal ι) (k : Index) (u : State ι) :=
  ∑ i, ∑ j, A k i j * (u i * u j)

def Signal (c : ℝ) (A : Principal ι) : Prop :=
  ∀ (y : Space) (u : State ι), |∑ k, y k * moment A k u| ≤ c * ‖y‖ * total u

def act (A : Coefficients ι) (Y : Column ι) (i : ι) (z : Event) :=
  ∑ j, ∑ k, A k i j z * sd k (Y j) z

def density (Y : Column ι) (z : Event) := total (evaluate Y z)

def transport (A : Coefficients ι) (Y : Column ι) (k : Index) (z : Event) :=
  moment (coefficientsAt A z) k (evaluate Y z)

lemma total_nonneg (u : State ι) : 0 ≤ total u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma component_le_total (u : State ι) (i : ι) : u i * u i ≤ total u :=
  Finset.single_le_sum (f := fun i => u i * u i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma state_le_total (u : State ι) : ‖u‖ * ‖u‖ ≤ total u := by
  have hu : ‖u‖ ≤ Real.sqrt (total u) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs,sq_abs,sq]; exact component_le_total u i)
  exact (mul_self_le_mul_self (norm_nonneg _) hu).trans_eq
    (Real.mul_self_sqrt (total_nonneg _))

lemma state_component (u : State ι) (i : ι) : |u i| ≤ ‖u‖ :=
  norm_le_pi_norm u i

lemma product_le_total (u : State ι) (i j : ι) : |u i * u j| ≤ total u := by
  rw [abs_mul]
  exact (mul_le_mul (state_component _ _) (state_component _ _) (abs_nonneg _) (norm_nonneg _)).trans
    (state_le_total _)

lemma total_eq_zero {u : State ι} (hu : total u = 0) : ∀ i, u i = 0 := by
  intro i
  have h := (component_le_total u i).trans_eq hu
  nlinarith

lemma smooth_sum {F : Column ι} (h : ∀ i, SmoothAt (F i) z) :
    SmoothAt (fun y => ∑ i, F i y) z :=
  ContDiffAt.sum (s := Finset.univ) (fun i _ => h i)

lemma td_sum (F : Column ι) (h : ∀ i, SmoothAt (F i) z) :
    td (fun y => ∑ i, F i y) z = ∑ i, td (F i) z :=
  (HasDerivAt.fun_sum (A := fun i t => F i (t,z.2))
    (u := Finset.univ) (fun i _ => has_td (h i))).deriv

lemma sd_sum (F : Column ι) (h : ∀ i, SmoothAt (F i) z) (k : Index) :
    sd k (fun y => ∑ i, F i y) z = ∑ i, sd k (F i) z := by
  have hd := HasFDerivAt.fun_sum (A := fun i => atTime (F i) z.1)
    (u := Finset.univ) (fun i _ => ((smooth_space (h i)).differentiableAt (by simp)).hasFDerivAt)
  change fderiv ℝ (fun x => ∑ i, atTime (F i) z.1 x) z.2 (axis k) = _
  rw [hd.fderiv]
  simp [sd,diff]


end Wave
end Vacuum.Repair
