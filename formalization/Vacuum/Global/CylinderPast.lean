module

public import Vacuum.Global.CylinderTangent

/-!
# Every past causal curve in the physical future

The curve is locally absolutely continuous and causal almost everywhere.
The theorem covers finite or infinite past parameter intervals, arbitrary
speed normalization, and changes of the local coordinate patch. It
provides an actual limit in the physical region with its base attached.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped NNReal
namespace Vacuum.Global.Cylinder.Reduced
variable {W : Type*} [MetricSpace W] (R : Reduced W)

/-- A future causal parametrization on an arbitrary interval. The
constants B and M bound the chart and velocity disks. They need only
be uniform for the individual compact cylinder. -/
structure Track (I : Set ℝ) (γ : ℝ → ℝ × W) where
  interval : OrdConnected I
  active : MapsTo γ I R.future
  ac : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → AbsolutelyContinuousOnInterval γ a b
  lipschitz : ∃ L : ℝ≥0, LipschitzOnWith L R.Θ (full R.K)
  B : ℝ
  M : ℝ
  nonneg : 0 ≤ B
  positive : 0 < M
  tangent : ∀ᵐ t, t ∈ I → Nonempty (R.Tangent γ t B M)

namespace Track
variable {R} {I : Set ℝ} {γ : ℝ → ℝ × W} {G : Set (ℝ × W)}
    {a b C S : ℝ} {l : Filter ℝ} [NeBot l]
    (h : R.Track I γ)
include h

theorem time_ac (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (Prod.fst ∘ γ) a b := by
  have he : LipschitzWith 1 (Prod.fst : ℝ × W → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one,one_mul,Prod.dist_eq] using
      (le_max_left (dist x.1 y.1) (dist x.2 y.2))
  exact he.comp_absolutelyContinuousOnInterval (h.ac a ha b hb hab)

theorem weight_ac (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (weight C R.Θ ∘ γ) a b := by
  obtain ⟨K,hK⟩ := h.lipschitz
  have hm : MapsTo γ (uIcc a b) (full R.K) := by
    rw [uIcc_of_le hab]
    exact fun _ ht => (h.active (h.interval.out ha hb ht)).1.1
  have ht : MapsTo (Prod.fst ∘ γ) (uIcc a b) (Icc (0:ℝ) π) := fun _ hy => (hm hy).1
  have hd : ContDiff ℝ 1 (fun t : ℝ => exp (-C*t)) :=
    (contDiff_const.mul contDiff_id).exp
  obtain ⟨L,he⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
    (isCompact_Icc (a := 0) (b := π))
  exact (he.comp_absolutelyContinuousOnInterval ht (h.time_ac ha hb hab)).mul
    (hK.comp_absolutelyContinuousOnInterval hm (h.ac a ha b hb hab))

theorem distance_le (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    dist (γ a) (γ b) ≤ (h.M*h.M) * ((γ b).1 - (γ a).1) := by
  refine ac_distance hab (h.ac _ ha _ hb hab) (h.time_ac ha hb hab) ?_
  filter_upwards [h.tangent] with t ht he
  obtain ⟨u⟩ := ht (h.interval.out ha hb he)
  exact u.distance_bound h.positive.le _

theorem weight_le (H : R.LocalComparison G) (hS : 0 ≤ S)
    (hs : ∀ z ∈ full R.K, R.s z ≤ S) (hC : S/R.d*h.B < C)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    weight C R.Θ (γ b) ≤ weight C R.Θ (γ a) := by
  apply ac_decrease hab (h.weight_ac ha hb hab)
  filter_upwards [h.tangent] with t ht he
  have hi := h.interval.out ha hb he
  obtain ⟨u⟩ := ht hi
  exact u.weight_bound H (h.active hi) h.nonneg hS (hs _ (h.active hi).1.1) hC

theorem endpoint (H : R.LocalComparison G) (hl : PastFilter l I) :
    ∃ z ∈ R.positive, Tendsto γ l (𝓝 z) := by
  have hpos := h.positive
  have hv : MapsTo γ I (closure R.future) := fun _ hy => subset_closure (h.active hy)
  have hlo : BddBelow ((Prod.fst ∘ γ) '' I) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (h.active ht).2.le
  obtain ⟨z,hz,ht⟩ := hl.endpoint (closure_compact R) hv (mul_pos hpos hpos) hlo
    (fun _ ha _ hb hab => h.distance_le ha hb hab)
  obtain ⟨S,hS,hs⟩ := R.scalar_upper
  obtain ⟨C,hC⟩ := exists_gt (S/R.d*h.B)
  obtain ⟨b,hb⟩ := hl.inside.exists
  have hw : weight C R.Θ (γ b) ≤ weight C R.Θ z := by
    apply ge_of_tendsto ((weight_cont R.cont).continuousAt.tendsto.comp ht)
    filter_upwards [hl.inside,hl.before _ hb] with t he he'
    exact h.weight_le H hS hs hC he hb he'
  have hθ := weight_pos.mp
    ((weight_pos.mpr (future_value (h.active hb))).trans_le hw)
  exact ⟨z,H.recover hz hθ,ht⟩

/-- A past-inextendible curve, expressed by exclusion of any regular
interior endpoint, must arrive at a point of the open base. -/
theorem base (H : R.LocalComparison G) (hl : PastFilter l I)
    (hne : ∀ z ∈ R.future, ¬ Tendsto γ l (𝓝 z)) :
    ∃ x ∈ interior R.K, Tendsto γ l (𝓝 (0,x)) := by
  obtain ⟨⟨t,x⟩,hz,ht⟩ := h.endpoint H hl
  rcases (show 0 ≤ t from hz.1.1.1).eq_or_lt with he|he
  · subst t
    exact ⟨x,positive_base_iff.mp hz,ht⟩
  exact (hne _ ⟨hz,he⟩ ht).elim

end Track
end Vacuum.Global.Cylinder.Reduced
