module

public import Vacuum.Repair.WindowJets

/-!
# Smooth spacetime-dependent waves from classical Cauchy data through orders m+1 and m
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Einstein Hyper

variable {ι : Type} [Fintype ι] {m : ℕ} {p : Space} {ℓ e T : ℝ}
    {D E U : Wave.Field ι}

omit [Fintype ι] in
lemma localJet.compact (h : localJet m p ℓ e U) (hℓ : 0 < ℓ) (hl : ℓ ≤ 1) (he : 0 ≤ e) :
    SmallSlice m 4 (cutPrice m 2 * e) (clipped p ℓ U) := by
  have hr : (0:ℝ) < 2 := by norm_num
  have hout (i : ι) (x : Space) (hx : 5/4*2 < ‖x‖) : clipped p ℓ U i =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simp [clipped,gate_outside hr hy.le]
  refine ⟨⟨?_,fun i x hx => (hout i x (by linarith)).eq_of_nhds⟩,?_⟩
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases le_or_gt ‖x‖ (5/4*2) with hx|hx
    · exact (gate_smooth _).contDiffAt.mul (h.scale hℓ hl he hx i).1
    exact contDiffAt_const.congr_of_eventuallyEq (hout i x hx)
  intro i w hw x
  rcases le_or_gt ‖x‖ (5/4*2) with hx|hx
  · have hg : AtMost w.length (jetPeak (gate 2) m) x (gate 2) :=
      fun v hv => jetPeak_bound (contDiff_infty.mp (gate_smooth 2) m) (gate_compact hr)
        v (hv.trans hw) x
    have hf : AtMost w.length e x (U i ∘ shiftScale p ℓ) :=
      fun v hv => (h.scale hℓ hl he hx i).2 v (hv.trans hw)
    exact (AtMost.product w hg hf (gate_smooth _).contDiffAt (h.scale hℓ hl he hx i).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hw) (jetPeak_pos ..).le) he)
  rw [(jet_local (hout i x hx) w).eq_of_nhds,jet_zero,Pi.zero_apply,abs_zero]
  exact mul_nonneg (cutPrice_pos ..).le he

omit [Fintype ι] in
lemma initial_local (hd : localJet (m+1) p ℓ e D) (he : localJet m p ℓ e E) :
    localJet m p ℓ e (initialJet D E) := by
  intro x hx
  rintro ⟨i,_|(_|k)⟩
  · exact ⟨(hd x hx i).1,(hd x hx i).2.drop⟩
  · exact he x hx i
  exact ⟨(((hd x hx i).1.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const),
    (hd x hx i).2.diff k⟩

theorem classical_cost (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ p ℓ, 0 < ℓ → ℓ ≤ 1 → ∀ e, 0 ≤ e → ∀ U : Wave.Field ι,
      localJet m p ℓ e U → window m p ℓ (C*e) U := by
  obtain ⟨K,hK,hk⟩ := slice_cost ι m (by norm_num : (0:ℝ) < 4)
  refine ⟨K*cutPrice m 2,mul_pos hK (cutPrice_pos ..),fun p ℓ hℓ hl e he U hu => ?_⟩
  have hh := hu.compact hℓ hl he
  rw [mul_assoc]
  refine ⟨_,hh.1,hk _ (mul_nonneg (cutPrice_pos ..).le he) _ hh,fun x hx i => ?_⟩
  rw [clipped,Pi.mul_apply,gate_inside (by norm_num : (0:ℝ)<2) hx.le,one_mul]
  rfl

namespace Equation

theorem classical {Q : Equation ι} {K : Set Event} {P : Event × Inputs ι → Prop}
    (hK : IsCompact K) (h : ∀ p ∈ K, Q.Background p)
    (hp : ∀ p ∈ K, ∀ᶠ ξ in 𝓝 (p,(0 : Inputs ι)), P ξ) (hm : 7 ≤ m) (ht : 0 < T) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ K, ∀ ℓ, 0 < ℓ → ℓ ≤ b →
      ∀ ε > (0:ℝ), ε ≤ b → ∀ D E : Wave.Field ι,
        localJet (m+1) q.2 ℓ ε D → localJet m q.2 ℓ ε E →
      ∃ U, Q.Solution (interiorBox q ℓ T) U ∧ agrees q ℓ D E U ∧ controlled m q ℓ T (C*ε) U ∧
        ∀ z ∈ interiorBox q ℓ T, P (z,arguments U z) := by
  obtain ⟨a,ha,A,hA,go⟩ := Equation.launch hK h hp hm ht
  obtain ⟨B,hB,init⟩ := classical_cost (Slot ι) m
  let b := min 1 (min a (a/B))
  have hb : 0 < b := lt_min one_pos (lt_min ha (div_pos ha hB))
  refine ⟨b,hb,A*B,mul_pos hA hB,fun q hq ℓ hl hl' ε he he' D E hd hv => ?_⟩
  have hw := init q.2 ℓ hl (hl'.trans (min_le_left ..)) ε he.le _ (initial_local hd hv)
  rw [mul_assoc]
  exact go q hq ℓ hl (hl'.trans ((min_le_right ..).trans (min_le_left ..))) _
    (mul_pos hB he) (by
      rw [mul_comm]
      exact (le_div_iff₀ hB).mp (he'.trans ((min_le_right ..).trans (min_le_right ..)))) D E hw

end Equation
end LocalWave
end Vacuum.Repair
