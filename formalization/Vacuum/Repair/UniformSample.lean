module

public import Vacuum.Repair.SampleMap

/-!
# A uniform scale and energy constant for changes of variables on a compact set
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder.System
variable {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → Base ι → ℝ} {p : Event}
    {m : ℕ} {b C b' C' : ℝ}

lemma costAt.mono (h : costAt f m p b C) (hb : b' ≤ b) (hc : C ≤ C') :
    costAt f m p b' C' := by
  intro U hu he d hd hd'
  obtain ⟨V,hv,hs,hf⟩ := h U hu (he.trans hb) d hd (hd'.trans hb)
  exact ⟨V,hv,hs.trans (mul_le_mul_of_nonneg_right hc (size_nonneg _ _)),hf⟩

lemma saddle {r : ℝ} (hr : 0 < r) (K : ℝ) :
    ∃ d > (0:ℝ), d + K*d ≤ 1 ∧ embedding 4 * (d+K*d) ≤ r := by
  have he : ∀ᶠ d : ℝ in 𝓝 0, d + K*d ≤ 1 ∧ embedding 4 * (d+K*d) ≤ r := by
    have hd : Continuous (fun d : ℝ => d+K*d) := by fun_prop
    have hs : ∀ᶠ d : ℝ in 𝓝 0, d + K*d ≤ 1 := (hd.tendsto 0).eventually (Iic_mem_nhds (a:=1) (by simp))
    exact hs.and (((continuous_const (y:=embedding 4)).mul hd).tendsto 0 |>.eventually
      (Iic_mem_nhds (a:=r) (by simpa using hr)))
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

theorem applicable.local_cost (hf : applicable f p) (hm : 7 ≤ m) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ ball p b, costAt f m q b C := by
  obtain ⟨r,hr,hA,hf'⟩ := hf.linear
  obtain ⟨C,hC,hc⟩ := multiply_cost hm hA
  obtain ⟨K,_,hk⟩ := label_bound m
  obtain ⟨b,hb,hb₁,hb₂⟩ := saddle hr K
  refine ⟨b,hb,C,hC,fun q hq U hu he d hd hd' => ?_⟩
  let V := initial (q-p) d 0 U
  have hv : Slice 4 V := initial_slice hu
  have hw : size m V ≤ b+K*b := (initial_bound m U).trans
    (add_le_add he (hk b hb.le _ (by rw [← dist_eq_norm]; exact (mem_ball.mp hq).le)
      d 0 (by rw [abs_of_pos hd]; exact hd') (by simpa using hb.le)))
  have hx (x) : ‖atPoint V x‖ ≤ r := (hv.values (m:=m) (by norm_num) (by omega) x).trans
    ((mul_le_mul_of_nonneg_left hw (embedding_nonneg _)).trans hb₂)
  have hh := hc V hv (hw.trans hb₁) hx U hu
  refine ⟨_,hh.1,hh.2,fun x hx' j => ?_⟩
  have ht := hf' _ (hx x) j
  rw [show sample p (atPoint V x) = _ from sample_initial p q d U hx'] at ht
  exact ht

theorem uniform_compact {K : Set Event} (hK : IsCompact K)
    {P : Event → ℝ → ℝ → Prop}
    (h : ∀ p ∈ K, ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ ball p b, P q b C)
    (hm : ∀ p b C b' C', P p b C → 0 < b' → b' ≤ b → C ≤ C' → P p b' C') :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ p ∈ K, P p b C := by
  classical
  choose! b hb C hc go using h
  obtain ⟨I,hi,cover⟩ := hK.elim_nhds_subcover (fun p => ball p (b p))
    (fun p hp => ball_mem_nhds _ (hb _ hp))
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p ∈ I, d ≤ b p :=
    (eventually_all_finset I).mpr fun p hp =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hb p (hi p hp)))
  have hD : ∀ᶠ D : ℝ in atTop, ∀ p ∈ I, C p ≤ D :=
    (eventually_all_finset I).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨d,d₀,hb'⟩ := (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and hd |>.exists
  obtain ⟨D,D₀,hc'⟩ := ((eventually_gt_atTop 0).and hD).exists
  refine ⟨d,d₀,D,D₀,fun q hq => ?_⟩
  obtain ⟨p,hp,hq'⟩ := mem_iUnion₂.mp (cover hq)
  exact hm q _ _ _ _ (go p (hi p hp) q hq') d₀ (hb' p hp) (hc' p hp)

theorem uniform_cost {K : Set Event} (hK : IsCompact K)
    (h : ∀ p ∈ K, applicable f p) (hm : 7 ≤ m) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ K, costAt f m q b C :=
  uniform_compact hK (fun p hp => (h p hp).local_cost hm)
    (fun _ _ _ _ _ hs _ hb hc => hs.mono hb hc)

end LocalWave
end Vacuum.Repair
