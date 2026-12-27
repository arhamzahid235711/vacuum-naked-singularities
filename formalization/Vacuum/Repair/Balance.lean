module

public import Vacuum.Repair.Columns

/-!
# Exact local energy identity with variable symmetric matrices and lower-order forcing
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {z : Event} {Y : Column ι} {A : Coefficients ι}

def remainder (A : Coefficients ι) (Y : Column ι) (i : ι) (z : Event) :=
  td (Y i) z - act A Y i z

def varying (A : Coefficients ι) (Y : Column ι) (k : Index) (z : Event) :=
  ∑ i, ∑ j, sd k (A k i j) z * (Y i z * Y j z)

lemma density_smooth (hy : ∀ i, SmoothAt (Y i) z) :
    SmoothAt (density Y) z :=
  smooth_sum (F := fun i => Y i * Y i) (fun i => (hy i).mul (hy i))

lemma transport_smooth (hy : ∀ i, SmoothAt (Y i) z)
    (ha : ∀ k i j, SmoothAt (A k i j) z) (k : Index) :
    SmoothAt (transport A Y k) z :=
  smooth_sum (F := fun i w => ∑ j, (A k i j * (Y i * Y j)) w) fun i =>
    smooth_sum (F := fun j => A k i j * (Y i * Y j)) fun j =>
      (ha k i j).mul ((hy i).mul (hy j))

lemma density_derivative (hy : ∀ i, SmoothAt (Y i) z) :
    td (density Y) z = ∑ i, 2 * Y i z * td (Y i) z := by
  apply (td_sum (fun i => Y i * Y i) (fun i => (hy i).mul (hy i))).trans
  apply Finset.sum_congr rfl
  intro i _
  rw [td_mul (hy i) (hy i)]
  ring

omit [Fintype ι] in
lemma flux_term (hy : ∀ i, SmoothAt (Y i) z)
    (ha : ∀ k i j, SmoothAt (A k i j) z)
    (hs : ∀ k i j, A k i j z = A k j i z) (k : Index) (i j : ι) :
    sd k (A k i j * (Y i * Y j)) z =
      sd k (A k i j) z * (Y i z * Y j z) +
        (Y j z * (A k j i z * sd k (Y i) z) + Y i z * (A k i j z * sd k (Y j) z)) := by
  rw [sd_mul (G:=Y i * Y j) (ha k i j) ((hy i).mul (hy j)),sd_mul (hy i) (hy j),Pi.mul_apply,hs k i j]
  ring

lemma flux_derivative (hy : ∀ i, SmoothAt (Y i) z)
    (ha : ∀ k i j, SmoothAt (A k i j) z)
    (hs : ∀ k i j, A k i j z = A k j i z) (k : Index) :
    sd k (transport A Y k) z = varying A Y k z +
      ∑ i, ∑ j, 2 * Y i z * (A k i j z * sd k (Y j) z) := by
  let G (i j : ι) := A k i j * (Y i * Y j)
  have hg (i j) : SmoothAt (G i j) z := (ha k i j).mul ((hy i).mul (hy j))
  apply (sd_sum (fun i y => ∑ j, G i j y) (fun i => smooth_sum (hg i)) k).trans
  simp_rw [fun i => sd_sum (G i) (hg i) k]
  simp only [G,flux_term hy ha hs,Finset.sum_add_distrib]
  congr 1
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem balance (hy : ∀ i, SmoothAt (Y i) z)
    (ha : ∀ k i j, SmoothAt (A k i j) z)
    (hs : ∀ k i j, A k i j z = A k j i z) :
    td (density Y) z - ∑ k, sd k (transport A Y k) z =
      (∑ i, 2 * Y i z * remainder A Y i z) - ∑ k, varying A Y k z := by
  simp_rw [density_derivative hy,flux_derivative hy ha hs]
  rw [Finset.sum_add_distrib]
  have hh : (∑ k, ∑ i, ∑ j, 2 * Y i z * (A k i j z * sd k (Y j) z)) =
      ∑ i, 2 * Y i z * act A Y i z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp [act,Finset.mul_sum]
  rw [hh]
  simp only [remainder,mul_sub,Finset.sum_sub_distrib]
  ring


end Wave
end Vacuum.Repair
