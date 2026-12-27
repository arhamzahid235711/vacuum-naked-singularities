module

public import Vacuum.Repair.StaticLaw

/-!
# Spatial Lipschitz composition without a loss of derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r R e : ℝ} {m : ℕ}
    {f : κ → State ι → ℝ} {U V : Field ι}

lemma coeff_gap (hr : 0 < r) {g : State ι → ℝ} (hg : Coeff r g) (w : Word) :
    ∃ C ≥ (0:ℝ), ∀ R U V, SmallSlice w.length R r U → SmallSlice w.length R r V →
    ∀ x d, 0 ≤ d → JetDifference w.length d U V x →
      |jet w (g ∘ atPoint U) x - jet w (g ∘ atPoint V) x| ≤ C*d := by
  obtain ⟨C,hC,h⟩ := mixed_coeff (stationary ι hr) hg (w.map some)
  refine ⟨C,hC,fun R U V hu hv x d hd he => ?_⟩
  have hh := h 1 x 1 (still U) (still V)
    (static_solution hr _ _ _ hu.1 (hu.state hr.le))
    (static_solution hr _ _ _ hv.1 (hv.state hr.le))
  rw [List.length_map] at hh
  have hm := hh (fun y _ i u hu' => hu.2 i u hu' y.2)
    (fun y _ i u hv' => hv.2 i u hv' y.2) (0,x) (by simp [cyl]) d hd he
  rw [← iter_still (hg.comp hu.1 (hu.state hr.le)) w,
    ← iter_still (hg.comp hv.1 (hv.state hr.le)) w]
  exact hm

theorem map_difference (hr : 0 < r) (hf : ∀ i, Coeff r (f i)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ R U V, SmallSlice m R r U → SmallSlice m R r V →
    ∀ x d, 0 ≤ d → JetDifference m d U V x →
      JetDifference m (C*d) (applyState f U) (applyState f V) x := by
  choose K hK hk using (fun i w => coeff_gap hr (hf i) w)
  let C := ∑ i, ∑ w ∈ words m, K i w
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ => hK i w
  refine ⟨1+C,by positivity,fun R U V hu hv x d hd he i w hw => ?_⟩
  have hle : K i w ≤ C :=
    (Finset.single_le_sum (f:=K i) (fun w _ => hK i w) (mem_words.mpr hw)).trans
      (Finset.single_le_sum (f:=fun j => ∑ w ∈ words m, K j w)
        (fun j _ => Finset.sum_nonneg fun w _ => hK j w) (Finset.mem_univ i))
  exact (hk i w R U V (hu.weaken hw le_rfl) (hv.weaken hw le_rfl) x d hd
    (fun j v hv => he j v (hv.trans hw))).trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_add_of_nonneg_left zero_le_one)) hd)

structure SmoothMap (f : κ → State ι → ℝ) : Prop where
  zero : ∀ i, f i 0 = 0
  regular : ∀ᶠ u in 𝓝 (0 : State ι), ∀ i, ContDiffAt ℝ ∞ (f i) u

omit [Fintype κ] in
lemma SmoothMap.radius (h : SmoothMap f) : ∃ r > (0:ℝ), ∀ i, Coeff r (f i) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h.regular
  refine ⟨r/2,half_pos hr,fun i => ⟨fun u hu => hb ?_ i⟩⟩
  rw [mem_ball,dist_zero_right]
  exact hu.trans_lt (half_lt_self hr)

omit [Fintype κ] in
lemma SmoothMap.support (h : SmoothMap f) (hr : 0 < r) (hf : ∀ i, Coeff r (f i))
    (hu : SmallSlice m R r U) : Slice R (applyState f U) := by
  refine ⟨fun i => (hf i).comp hu.1 (hu.state hr.le),fun i x hx => ?_⟩
  have he : atPoint U x = 0 := funext fun j => hu.1.outside j x hx
  simp [applyState,he,h.zero]


end Wave
end Vacuum.Repair
