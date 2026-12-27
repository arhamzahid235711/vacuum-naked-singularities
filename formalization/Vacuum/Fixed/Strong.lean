module

public import Vacuum.Fixed.Inverse

/-!
# Strong continuity tested on single modes

For families of scalar operators one order below the construction,
it suffices to check a uniform bound and continuity on individual
harmonics. This avoids any use of operator-norm continuity of the
angular pullback. The map need only be defined on the weighted
high-order sequences.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
namespace Vacuum.Fixed

variable {X : Type*} [TopologicalSpace X]

/-- At the lower order the input index is shifted by j, the output
index always starts at zero. -/
structure ModeControl (j : ℕ) (S : Set X) (A : X → Coeff →ₗ[ℝ] Coeff) : Prop where
  bounded : ∃ M : ℝ, ∀ x ∈ S, ∀ v : Coeff, ‖lower 0 (A x v)‖ ≤ M * ‖lower j v‖
  single : ∀ i : ℕ, ContinuousOn (fun x ↦ lower 0 (A x (lp.single 2 i 1))) S

namespace ModeControl

variable {j : ℕ} {S : Set X} {A : X → Coeff →ₗ[ℝ] Coeff}

/-- Extend continuity on individual harmonics by density, using
the same bound for every point of the parameter set. -/
theorem continuous_fixed (H : ModeControl j S A) (v : Coeff) :
    ContinuousOn (fun x ↦ lower 0 (A x v)) S := by
  let a (i : ℕ) : Coeff := lp.single 2 i (v i)
  let s (m : ℕ) : Coeff := ∑ i ∈ Finset.range m, a i
  have hc (m : ℕ) : ContinuousOn (fun x ↦ lower 0 (A x (s m))) S := by
    simp only [s, map_sum]
    apply continuousOn_finsetSum
    intro i _
    have he : a i = v i • (lp.single 2 i 1 : Coeff) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    simp only [he, map_smul]
    exact (H.single i).const_smul (v i)
  obtain ⟨M, hM⟩ := H.bounded
  have hs : Tendsto s atTop (𝓝 v) :=
    (lp.hasSum_single (by norm_num) v).tendsto_sum_nat
  have ht : Tendsto (fun m ↦ M * ‖lower j (v - s m)‖) atTop (𝓝 0) := by
    have h := (((lower j).continuous.tendsto _).comp (hs.const_sub v)).norm.const_mul M
    simpa only [Function.comp_apply, sub_self, map_zero, norm_zero, mul_zero] using h
  have hu : TendstoUniformlyOn (fun m x ↦ lower 0 (A x (s m)))
      (fun x ↦ lower 0 (A x v)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with m hm x hx
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    exact lt_of_le_of_lt (hM x hx _) hm
  exact hu.continuousOn (Eventually.of_forall hc).frequently

/-- Simultaneously varying the chart and the twist. -/
theorem tendsto {ι : Type*} {l : Filter ι} {x : X} {w : ι → X} {v : Coeff} {f : ι → Coeff}
    (H : ModeControl j S A) (hx : x ∈ S) (hw : Tendsto w l (𝓝[S] x))
    (hf : Tendsto (fun i ↦ lower j (f i)) l (𝓝 (lower j v))) :
    Tendsto (fun i ↦ lower 0 (A (w i) (f i))) l (𝓝 (lower 0 (A x v))) := by
  obtain ⟨M, hM⟩ := H.bounded
  apply tendsto_of_tendsto_of_dist (((H.continuous_fixed v) x hx).tendsto.comp hw)
  have ht : Tendsto (fun i ↦ M * ‖lower j v - lower j (f i)‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using (hf.const_sub (lower j v)).norm.const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ht
  filter_upwards [(tendsto_nhdsWithin_iff.mp hw).2] with i hi
  simp only [Function.comp_apply, dist_eq_norm, ← map_sub]
  exact hM (w i) hi _

/-- In particular, all output modes converge with their original
weights. -/
theorem coord {ι : Type*} {l : Filter ι} {x : X} {w : ι → X} {v : Coeff} {f : ι → Coeff}
    (H : ModeControl j S A) (hx : x ∈ S) (hw : Tendsto w l (𝓝[S] x))
    (hf : Tendsto (fun i ↦ lower j (f i)) l (𝓝 (lower j v))) (a : ℕ) :
    Tendsto (fun i ↦ A (w i) (f i) a) l (𝓝 (A x v a)) :=
  coord_of_lower_tendsto (f := fun i ↦ A (w i) (f i)) (H.tendsto hx hw hf) a

end ModeControl
end Vacuum.Fixed
