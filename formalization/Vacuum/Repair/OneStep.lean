module

public import Vacuum.Repair.Production

/-!
# The actual one-step energy estimate with time increments of squared mesh size
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ} {U V : Field ι}

def production (p : ℕ) (U V : Field ι) :=
  ∑ w ∈ words p, ∑ i, pair (jet w (U i)) (jet w (V i))

theorem energy_euler (hu : Slice R U) (hv : Slice R V) (p : ℕ) (t : ℝ) :
    energy p (U+t • V) = energy p U + 2*t*production p U V + t^2*energy p V := by
  simp only [energy, wordEnergy, production, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro i _
  change square (jet w (U i+t • V i)) = _
  rw [jet_add_smooth (hu.smooth i) (((hv.test i).smul t).smooth),
    jet_smul_smooth (hv.smooth i)]
  exact ((hu.test i).jets w).euler ((hv.test i).jets w) t

lemma growth_algebra {X Y A B s τ e : ℝ} (hτ : 0 < τ) (hs : |s| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : |X| ≤ A * e^2) (hy : |Y| ≤ B * (e/τ)^2) :
    e^2 + 2*(s*τ^2)*X + (s*τ^2)^2*Y ≤ ((1+(2*A+B)*τ^2)*e)^2 := by
  have hx' : 2*(s*τ^2)*X ≤ 2*τ^2 * (A * e^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg τ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hs)
      (by norm_num)) hx (abs_nonneg _) (by positivity)
  have hy' : (s*τ^2)^2*Y ≤ (τ^2)^2 * (B * (e/τ)^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul _ hy (abs_nonneg _) (sq_nonneg _)
    rw [sq_le_sq,abs_mul,abs_of_nonneg (sq_nonneg τ)]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  have he : (τ^2)^2 * (B*(e/τ)^2) = τ^2 * (B*e^2) := by field_simp
  rw [he] at hy'
  have hp : 0 ≤ (2*A+B)*τ^2 := by positivity
  apply (add_le_add (add_le_add_right hx' _) hy').trans
  rw [mul_pow]
  apply le_trans (b := (1+(2*A+B)*τ^2)*e^2) (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

namespace Law
open Batch
variable (L : Law ι r)

theorem production_estimate (hp : 7 ≤ p) (hR : 0 < R) :
    Quadratic (Ω := Batch ι p R r M) energyScale
      (fun q => production p q.U (L.rhs R q.τ q.U)) :=
  by
    have hh : Quadratic (Ω := Batch ι p R r M) energyScale
        (fun q => ∑ w ∈ words p, ∑ i, pair (jet w (q.U i)) (partJet w (L.action i) q)) :=
      Quadratic.sum (e := (energyScale : Batch ι p R r M → ℝ)) (words p) (fun w (q : Batch ι p R r M) => ∑ i : ι, pair (jet w (q.U i)) (partJet w (L.action i) q))
        fun w hw => L.action_energy (M := M) hp hR w (mem_words.mp hw)
    simpa only [production,partJet,action] using hh

theorem square_estimate (hp : 7 ≤ p) (hR : 0 < R) :
    Quadratic (Ω := Batch ι p R r M) crudeScale (fun q => energy p (L.rhs R q.τ q.U)) :=
  Quadratic.sum (words p) (fun w q => ∑ i, square (partJet w (L.action i) q))
    fun w hw => Quadratic.sum Finset.univ (fun i q => square (partJet w (L.action i) q))
      fun i _ => (L.action_crude hp hR w (mem_words.mp hw) i).quadratic

theorem growth (hp : 7 ≤ p) (hR : 0 < R) (M : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ q : Batch ι p R r M, ∀ s : ℝ, |s| ≤ 1 →
      size p (L.update R q.τ s q.U) ≤ (1+C*q.τ^2)*size p q.U := by
  obtain ⟨A,hA,hx⟩ := L.production_estimate (M := M) hp hR
  obtain ⟨B,hB,hy⟩ := L.square_estimate (M := M) hp hR
  refine ⟨2*A+B,by positivity,fun q s hs => ?_⟩
  have hq := q.scale_nonneg
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hq)
  rw [size_sq,update,energy_euler q.slice (L.rhs_slice hR q.slice q.range _)]
  have hh := growth_algebra q.pos hs hA hB (hx q) (hy q)
  simp only [energyScale,size_sq] at hh
  exact hh

end Law

end Wave
end Vacuum.Repair
