module

public import Vacuum.Repair.Extract

/-!
# Uniform spatial Taylor estimates passed through the common limit
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def spatialLinear (a : Shift) : Space →L[ℝ] ℝ := ∑ i, a i • EuclideanSpace.proj i

lemma spatialLinear_apply (a : Shift) (x : Space) : spatialLinear a x = ∑ i, a i * x i := by
  simp [spatialLinear,Index,Fin.sum_univ_three]

@[simp] lemma spatialLinear_axis (a : Shift) (i : Index) :
    spatialLinear a (axis i) = a i := by
  simp [spatialLinear_apply,axis_eval]

variable {A T t : ℝ} {f : Scalar} {F : Fields (Tick T)}

theorem quadratic_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {l : E →L[ℝ] ℝ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, |u y-u x-l (y-x)| ≤ A*‖y-x‖^2) : HasFDerivAt u l x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have ht : Tendsto (fun y => A*‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id).sub
      (tendsto_const_nhds (x := x))).norm.const_mul A)
  filter_upwards [h,ht.eventually_lt_const hc] with y hy hh
  rw [Real.norm_eq_abs]
  apply hy.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

theorem spatial_taylor (hf : Differentiable ℝ f)
    (h : ∀ i x y, |diff i f x - diff i f y| ≤ A * ‖x-y‖) (hA : 0 ≤ A)
    (x y : Space) :
    |f x-f y-spatialLinear (fun i => diff i f y) (x-y)| ≤ 6*A*‖x-y‖^2 := by
  let l := spatialLinear (fun i => diff i f y)
  have hd : Differentiable ℝ (f-(l : Scalar)) := hf.sub l.differentiable
  have hh (i : Index) (z : Space) (hz : ‖x-z‖ ≤ ‖x-y‖) :
      |diff i (f-(l : Scalar)) z| ≤ 2*A*‖x-y‖ := by
    rw [diff,((hf z).hasFDerivAt.sub l.hasFDerivAt).fderiv]
    change |diff i f z - l (axis i)| ≤ _
    rw [show l (axis i) = diff i f y from spatialLinear_axis _ _]
    have ht := norm_sub_le_norm_sub_add_norm_sub z x y
    rw [norm_sub_rev z x] at ht
    exact (h i z y).trans (by nlinarith)
  have hh' := finite_difference (norm_nonneg (x-y)) le_rfl hd
    (fun _ => 2*A*‖x-y‖) hh
  simp only [Pi.sub_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Index,Fintype.card_fin,Nat.cast_ofNat] at hh'
  rw [map_sub,← sub_sub_sub_comm]
  exact hh'.trans (le_of_eq (by ring))

lemma Steady.space_lip (h : Steady F) (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ q x y,
      |partJet w F q x - partJet w F q y| ≤ A*‖x-y‖ := by
  choose B hB hb using fun i => (h (i::w)).estimate
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),fun q x y => ?_⟩
  exact finite_difference (norm_nonneg _) le_rfl (((h w).nice q).differentiable (by simp))
    B (fun i z _ => hb i q z)

lemma Steady.taylor (h : Steady F) (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ q x y,
      |partJet w F q x - partJet w F q y -
        spatialLinear (fun i => partJet (i::w) F q y) (x-y)| ≤ A*‖x-y‖^2 := by
  choose B hB hb using fun i => h.space_lip (i::w)
  let C := ∑ i, B i
  have hc : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨6*C,by positivity,fun q => ?_⟩
  apply spatial_taylor (((h w).nice q).differentiable (by simp)) _ hc
  intro i x y
  exact (hb i q x y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i)) (norm_nonneg _))

end Wave
end Vacuum.Repair
