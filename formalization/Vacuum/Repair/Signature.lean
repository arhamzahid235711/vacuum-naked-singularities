module

public import Vacuum.Repair.WaveCauchy
public import Vacuum.Geometry.Lorentz

/-!
# Indefinite Gram–Schmidt and openness of signature at the flat metric
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def Orthonormal (g : Bilinear) (E : Fin 4 → Vec) (s : Finset (Fin 4)) : Prop :=
  ∀ i ∈ s, ∀ j, g (E i) (E j) = if j = i then Vacuum.Geometry.sign i else 0


theorem frames_near {X : Type*} [TopologicalSpace X] {x : X} {g : X → Bilinear}
    (hc : ContinuousAt g x) (h₀ : g x = minkowski)
    (hs : ∀ y u v, g y u v = g y v u) (s : Finset (Fin 4)) :
    ∃ E : X → Fin 4 → Vec, (∀ i, E x i = Vacuum.Geometry.axis i) ∧
      (∀ i, ContinuousAt (fun y => E y i) x) ∧ ∀ᶠ y in 𝓝 x, Orthonormal (g y) (E y) s := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Vacuum.Geometry.axis,fun _ => rfl,fun _ => continuousAt_const,
      Eventually.of_forall fun _ _ hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @insert i s hi ih =>
    obtain ⟨E,he,hcE,ho⟩ := ih
    let a y := sign i * g y (E y i) (E y i)
    have ha : ContinuousAt a x := continuousAt_const.mul
      ((hc.clm_apply (hcE i)).clm_apply (hcE i))
    have ha₀ : a x = 1 := by simp [a,h₀,he,minkowski_axis]
    let w y := (Real.sqrt (a y))⁻¹ • E y i
    have hw : ContinuousAt w x := (ha.sqrt.inv₀ (by simp [ha₀])).smul (hcE i)
    have hw₀ : w x = Vacuum.Geometry.axis i := by simp [w,ha₀,he]
    let F y j := if j = i then w y else E y j - (sign i * g y (w y) (E y j)) • w y
    refine ⟨F,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simp [F,h,hw₀]
      simp [F,h,hw₀,h₀,he,minkowski_axis]
    · intro j
      by_cases h : j = i
      · simpa only [F,h,ite_true] using hw
      simp only [F,ite_eq_right h]
      exact (hcE j).sub ((continuousAt_const.mul
        ((hc.clm_apply hw).clm_apply (hcE j))).smul hw)
    filter_upwards [ho,continuousAt_const.eventually_lt ha
      (show (0:ℝ) < a x by simp [ha₀])] with y h hy
    have hun : g y (w y) (w y) = sign i := by
      simp only [w,map_smul]
      change (Real.sqrt (a y))⁻¹ * ((Real.sqrt (a y))⁻¹ * g y (E y i) (E y i)) = _
      have heq : Real.sqrt (a y) ^ 2 = sign i * g y (E y i) (E y i) :=
        Real.sq_sqrt hy.le
      have hn := Real.sqrt_ne_zero'.mpr hy
      field_simp
      rw [heq]
      linear_combination -(g y (E y i) (E y i)) * sign_mul_sign i
    have hz (j) (hj : j ∈ s) : g y (E y j) (w y) = 0 := by
      have hn : i ≠ j := fun heq => hi (heq ▸ hj)
      simp [w,h j hj,hn]
    have hf (j) (hj : j ∈ s) : F y j = E y j := by
      have hn : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [F,hn,hs y (w y),hz j hj]
    intro j hj l
    rcases Finset.mem_insert.mp hj with rfl|hj
    · by_cases hl : l = j
      · simpa [F,hl] using hun
      simp [F,hl,hun]
      linear_combination -(g y (w y) (E y l)) * sign_mul_sign j
    rw [hf j hj]
    by_cases hl : l = i
    · have hn : i ≠ j := fun heq => hi (heq ▸ hj)
      simp [F,hl,hz j hj,hn]
    simp [F,hl,hz j hj,h j hj]

def Signature (g : Bilinear) : Prop :=
  ∃ E : Vec ≃L[ℝ] Vec, ∀ a b, g (E a) (E b) = minkowski a b

theorem Orthonormal.signature {g : Bilinear} {E : Fin 4 → Vec}
    (h : Orthonormal g E Finset.univ) : Signature g := by
  let L : Vec →ₗ[ℝ] Vec := ∑ i, (coord i).toLinearMap.smulRight (E i)
  have hl (u : Vec) : L u = ∑ i, u i • E i := by simp [L]
  have hg (u v) : g (L u) (L v) = minkowski u v := by
    rw [hl u,hl v,minkowski_apply]
    simp only [map_sum,map_smul,smul_eq_mul]
    conv_lhs => change ∑ i, v i * (∑ j, u j • g (E j)) (E i)
    apply Finset.sum_congr rfl
    intro i _
    have hu : (∑ j, u j • g (E j)) (E i) = u i * sign i := by
      change (ContinuousLinearMap.apply ℝ ℝ (E i) : Covec →L[ℝ] ℝ)
        (∑ j, u j • g (E j)) = _
      simp only [map_sum,map_smul,smul_eq_mul]
      change ∑ j, u j * g (E j) (E i) = _
      simp [h _ (Finset.mem_univ _)]
    rw [hu]
    ring
  have hi : Function.Injective L := by
    intro x y hxy
    have he : minkowski x = minkowski y := ContinuousLinearMap.ext fun v => by
      rw [← hg,← hg,hxy]
    rw [← minkowski_left x,he,minkowski_left]
  exact ⟨(LinearEquiv.ofInjectiveEndo L hi).toContinuousLinearEquiv,hg⟩

theorem signatures_near {X : Type*} [TopologicalSpace X] {x : X} {g : X → Bilinear}
    (hc : ContinuousAt g x) (h₀ : g x = minkowski)
    (hs : ∀ y u v, g y u v = g y v u) : ∀ᶠ y in 𝓝 x, Signature (g y) := by
  obtain ⟨_,_,_,hf⟩ := frames_near hc h₀ hs Finset.univ
  exact hf.mono fun _ h => h.signature

end Einstein
end Vacuum.Repair
