module

public import Vacuum.Repair.Principal

/-!
# Homogeneous quadratic bounds for the energy production terms
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {Ω : Type*} {e f g : Ω → ℝ} {F G : Fields Ω}

def Quadratic (e f : Ω → ℝ) : Prop := ∃ C ≥ (0:ℝ), ∀ q, |f q| ≤ C * e q^2

namespace Quadratic

lemma zero (e : Ω → ℝ) : Quadratic e 0 :=
  ⟨0,le_rfl,by simp⟩

lemma add (hf : Quadratic e f) (hg : Quadratic e g) :
    Quadratic e (fun q => f q + g q) := by
  obtain ⟨A,hA,hF⟩ := hf
  obtain ⟨B,hB,hG⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun q => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hF q) (hG q))

lemma mul_const (hf : Quadratic e f) (t : ℝ) : Quadratic e (fun q => t * f q) := by
  obtain ⟨A,hA,hF⟩ := hf
  refine ⟨|t| * A,mul_nonneg (abs_nonneg _) hA,fun q => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF q) (abs_nonneg _)

lemma congr (hf : Quadratic e f) (h : ∀ q, g q = f q) : Quadratic e g := by
  rwa [funext h]

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, Quadratic e (f i)) :
    Quadratic e (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero e
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma symmetrize {ι : Type*} (s : Finset ι) (f : ι → ι → Ω → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, Quadratic e (fun q => f i j q + f j i q)) :
    Quadratic e (fun q => ∑ i ∈ s, ∑ j ∈ s, f i j q) := by
  have hh := sum s (fun i q => ∑ j ∈ s, (f i j q + f j i q))
    (fun i hi => sum s (fun j q => f i j q + f j i q) (h i hi))
  apply (hh.mul_const (1/2)).congr
  intro q
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := s) (t := s) (f := fun i j => f j i q)]
  ring

end Quadratic

lemma Controlled.quadratic (hf : Controlled e F) :
    Quadratic e (fun q => square (F q)) := by
  obtain ⟨A,_,h⟩ := hf
  refine ⟨A^2,sq_nonneg _,fun q => ?_⟩
  rw [abs_of_nonneg (square_nonneg _),← mul_pow]
  exact (h q).bound

lemma Controlled.pairing (hf : Controlled e F) (hg : Controlled e G) :
    Quadratic e (fun q => pair (F q) (G q)) := by
  obtain ⟨A,hA,hF⟩ := hf
  obtain ⟨B,hB,hG⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,fun q => ?_⟩
  exact ((hF q).cs (hG q)).trans (le_of_eq (by ring))

lemma Test.pair_sum {ι : Type*} (s : Finset ι) (g : ι → Scalar) {f : Scalar} (hf : Test f)
    (h : ∀ i ∈ s, Test (g i)) :
    pair f (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, pair f (g i) := by
  simp only [pair,Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => hf.integral_pair (h i hi))

end Wave
end Vacuum.Repair
