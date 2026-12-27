module

public import Vacuum.Repair.Triangular

/-!
# Strict hyperbolicity in coordinates whose time vector and covector are timelike
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

namespace Tri

def Positive (C : Tensor) := Symmetric C ∧ ∀ v : Shift, v ≠ 0 → 0 < form C v v

variable {C : Tensor}

lemma complete_first (hs : Symmetric C) (hp : 0 < C 0 0) (x y z : ℝ) :
    form C ![x,y,z] ![x,y,z] = (a C*x+b C*y+c C*z)^2 + second C*y^2 +
      2*(C 1 2-b C*c C)*y*z + (C 2 2-c C^2)*z^2 := by
  have ha : 0 < a C := Real.sqrt_pos.mpr hp
  have h₀ : a C ^ 2 = C 0 0 := Real.sq_sqrt hp.le
  have h₁ : a C * b C = C 0 1 := mul_div_cancel₀ _ ha.ne'
  have h₂ : a C * c C = C 0 2 := mul_div_cancel₀ _ ha.ne'
  simp only [form,Index,Fin.sum_univ_three,Matrix.cons_val]
  rw [hs 1 0,hs 2 0,hs 2 1,← h₀,← h₁,← h₂,second]
  ring

lemma complete_second (hs : Symmetric C) (hp : 0 < C 0 0) (hd : 0 < second C) (x y z : ℝ) :
    form C ![x,y,z] ![x,y,z] = (a C*x+b C*y+c C*z)^2 + (d C*y+e C*z)^2 +
      third C*z^2 := by
  have hd' : 0 < d C := Real.sqrt_pos.mpr hd
  have h₀ : d C ^ 2 = second C := Real.sq_sqrt hd.le
  have h₁ : d C * e C = C 1 2 - b C * c C := mul_div_cancel₀ _ hd'.ne'
  rw [complete_first hs hp,← h₀,← h₁,third]
  ring

theorem Positive.good (h : Positive C) : Good C := by
  have hp : 0 < C 0 0 := by
    have ht := h.2 ![1,0,0] (by intro hh; simpa using congrFun hh 0)
    simpa [form,Index,Fin.sum_univ_three] using ht
  have ha : 0 < a C := Real.sqrt_pos.mpr hp
  have hd : 0 < second C := by
    have ht := h.2 ![-b C / a C,1,0] (by intro hh; simpa using congrFun hh 1)
    rw [complete_first h.1 hp,mul_div_cancel₀ _ ha.ne'] at ht
    simpa using ht
  have hd' : 0 < d C := Real.sqrt_pos.mpr hd
  let y := -e C / d C
  have ht := h.2 ![-(b C*y+c C)/a C,y,1] (by intro hh; simpa using congrFun hh 2)
  refine ⟨h.1,hp,hd,?_⟩
  rw [complete_second h.1 hp hd,mul_div_cancel₀ _ ha.ne',show d C*y = -e C from
    mul_div_cancel₀ _ hd'.ne',show -(b C*y+c C)+b C*y+c C*1=0 by ring] at ht
  simpa using ht

lemma square_form (h : Good C) (v : Shift) :
    ∑ d, (∑ k, frame C d k * v k)^2 = form C v v := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h.square k j,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma invert (h : Good C) (v : Shift) (k : Index) :
    ∑ d, dual C k d * (∑ j, frame C d j * v j) = v k := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,h.left]
  exact eucl_sum k v

lemma restore (h : Good C) (v : Shift) (k : Index) :
    ∑ d, frame C k d * (∑ j, dual C d j * v j) = v k := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,h.right]
  exact eucl_sum k v

theorem Good.positive (h : Good C) : Positive C := by
  refine ⟨h.symm,fun v hv => ?_⟩
  rw [← square_form h]
  obtain ⟨i,hi⟩ : ∃ d, (∑ k, frame C d k * v k) ≠ 0 := by
    by_contra! hf
    apply hv
    funext k
    rw [← invert h v k]
    simp [hf]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

end Tri
end LocalWave
end Vacuum.Repair
