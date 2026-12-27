module

public import Vacuum.Repair.Contraction

/-!
# Closure of weighted balls under absolutely summable series
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair

variable {m : ℕ} {α d a C : ℝ} {c : ℕ → ℝ}

lemma Weighted.series {F : Family} (ha : 0 < a) (hd : 0 ≤ d)
    (hc : HasSum c C) (h : ∀ n, Weighted m α d a (c n) (F n)) : JetSeries m F := by
  refine ⟨fun n => (h n).regular,?_⟩
  intro w hw
  exact ⟨_,(hc.mul_right (a ^ (-(d+(w.length:ℝ))))).summable,
    fun n x => (h n).unweighted ha hd w hw x⟩

lemma Weighted.total {F : Family} (ha : 0 < a) (hd : 0 ≤ d)
    (hc : HasSum c C) (h : ∀ n, Weighted m α d a (c n) (F n)) :
    Weighted m α d a C (JetSeries.total F []) := by
  have hs := Weighted.series ha hd hc h
  refine ⟨hc.nonneg (fun n => (h n).nonneg), hs.contDiff,?_,?_⟩
  · intro w hw x
    exact (hs.jets_sum w hw x).norm_le_of_bounded (hc.mul_right _) (fun n => (h n).bound w hw x)
  intro w hw x y hxy
  exact ((hs.jets_sum w hw x).sub (hs.jets_sum w hw y)).norm_le_of_bounded
    ((hc.mul_right _).mul_right _) (fun n => (h n).holder w hw x y hxy)

namespace Potential

def total (F : ℕ → Potential) : Potential := fun x =>
  (∑' n, (F n x).1, fun i => ∑' n, (F n x).2 i)

lemma Bound.sumBound {F : ℕ → Potential} (ha : 0 < a) (hd : 0 ≤ d)
    (hc : HasSum c C) (h : ∀ n, Bound m α d a (c n) (F n)) :
    Bound m α d a C (total F) :=
  ⟨Weighted.total ha hd hc (fun n => (h n).h),
    fun i => Weighted.total ha hd hc (fun n => (h n).X i)⟩

lemma Bound.tail {F : ℕ → Potential} (ha : 0 < a) (hd : 0 ≤ d)
    (hc : HasSum c C) (h : ∀ n, Bound m α d a (c n) (F n)) (k : ℕ) :
    total F - (∑ n ∈ Finset.range k, F n) = total (fun n => F (n+k)) := by
  have hs := Weighted.series ha hd hc (fun n => (h n).h)
  have hv (i) := Weighted.series ha hd hc (fun n => (h n).X i)
  have he {u : ℕ → ℝ} (hu : Summable u) :
      (∑' n, u n) - (∑ n ∈ Finset.range k, u n) = ∑' n, u (n+k) := by
    rw [sub_eq_iff_eq_add', ← hu.sum_add_tsum_nat_add k]
  funext x
  simp only [Pi.sub_apply, Finset.sum_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_sum, Prod.snd_sum]
  refine ⟨he (hs.summable [] (by simp) x), ?_⟩
  funext i
  rw [Pi.sub_apply, Finset.sum_apply]
  exact he ((hv i).summable [] (by simp) x)

lemma Bound.separate {U : Potential} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ n, Bound m α d a (c n) U) : U = 0 := by
  have he {f : Scalar} (hf : ∀ n, Weighted m α d a (c n) f) (x : Space) : f x = 0 := by
    have ht : Tendsto (fun n => c n * radius a x ^ (-d)) atTop (𝓝 0) := by
      simpa using hc.mul_const (radius a x ^ (-d))
    exact abs_nonpos_iff.mp (ge_of_tendsto ht (.of_forall fun n => (hf n).value x))
  funext x
  exact Prod.ext (he (fun n => (h n).h) x) (funext fun i => he (fun n => (h n).X i) x)

end Potential
end Vacuum.Repair
