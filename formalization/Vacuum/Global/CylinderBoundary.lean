module

public import Vacuum.Global.PositiveCylinder

/-!
# The only future edge is at zero conformal factor

The physical portion of the compact closure is recovered exactly by
the sign of the factor. In particular the argument needs neither a
regular endpoint at timelike infinity nor a generator theorem for the
boundary of a causal future.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder.Reduced
variable {W : Type*} [TopologicalSpace W] {R : Reduced W}
    {G : Set (ℝ × W)} {z : ℝ × W}

theorem positive_base_iff {x : W} : (0,x) ∈ R.positive ↔ x ∈ interior R.K := by
  constructor
  · intro h
    exact (R.base _ h.1.2).mp (h.2 _ (left_mem_Icc.mpr le_rfl))
  intro h
  have hk := interior_subset h
  refine ⟨⟨⟨le_rfl,pi_pos.le⟩,hk⟩,?_⟩
  intro t ht
  rw [le_antisymm (show t ≤ 0 from ht.2) ht.1]
  exact (R.base _ hk).mpr h

theorem positive_value (h : z ∈ R.positive) : 0 < R.Θ z :=
  h.2 _ (right_mem_Icc.mpr h.1.1.1)

theorem future_value (h : z ∈ R.future) : 0 < R.Θ z := positive_value h.1

theorem base_entry {x : W} (hx : x ∈ interior R.K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (t,x) ∈ R.future := by
  have hp : (0,x) ∈ R.positive := positive_base_iff.mpr hx
  have hnear := positive_nhds R.cont hp.2 (show (0:ℝ) ≤ 0 by rfl)
  have htend : Tendsto (fun t : ℝ => (t,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually hnear,Ioo_mem_nhdsGT pi_pos] with t ht he
  exact ⟨⟨⟨⟨he.1.le,he.2.le⟩,interior_subset hx⟩,ht⟩,he.1⟩

theorem positive_subset_closure_future : R.positive ⊆ closure R.future := by
  rintro ⟨t,x⟩ hz
  rcases (show 0 ≤ t from hz.1.1.1).eq_or_lt with ht|ht
  · subst t
    have htend : Tendsto (fun t : ℝ => (t,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend (base_entry (positive_base_iff.mp hz))
  exact subset_closure (show (t,x) ∈ R.future from ⟨hz,ht⟩)

theorem closure_positive : closure R.positive = closure R.future := by
  refine Subset.antisymm (closure_minimal positive_subset_closure_future isClosed_closure) ?_
  exact closure_mono (show R.future ⊆ R.positive from fun _ hy => hy.1)

theorem closure_factor (hz : z ∈ closure R.future) : 0 ≤ R.Θ z := by
  exact closure_minimal (show R.future ⊆ {y | 0 ≤ R.Θ y} from
    fun _ hy => (future_value hy).le) (isClosed_le continuous_const R.cont) hz

variable [T2Space W]

theorem closure_full : closure R.future ⊆ full R.K :=
  closure_minimal (fun _ h => h.1.1) (isClosed_Icc.prod R.compact.isClosed)

theorem closure_compact (R : Reduced W) : IsCompact (closure R.future) :=
  (isCompact_Icc.prod R.compact).of_isClosed_subset isClosed_closure closure_full

namespace LocalComparison
variable (H : R.LocalComparison G)
include H

omit [T2Space W] in
theorem factor_history (hz : z ∈ R.positive) : Above R.Θ (R.Θ z) z := by
  have hn := (H.history_pos hz).sign hz.1 hz.2
  have ht := anti_history (z := z) R.cont (fun _ he => R.vertical _ (along hz.1 he)) hn
  exact fun _ he => ht.antitoneOn he (right_mem_Icc.mpr hz.1.1.1) he.2

theorem closure_history (hz : z ∈ closure R.future) : Above R.Θ (R.Θ z) z := by
  rw [above_iff (closure_full hz).1.1]
  intro a ha
  have hv : Continuous (fun z : ℝ × W => column z a) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  refine closure_minimal (t := {y | R.Θ y ≤ R.Θ (column y a)}) ?_
    (isClosed_le R.cont (R.cont.comp hv)) hz
  intro y hy
  exact (above_iff hy.2.le).mp (H.factor_history hy.1) a ha

theorem recover (hz : z ∈ closure R.future) (hp : 0 < R.Θ z) : z ∈ R.positive :=
  ⟨closure_full hz,fun t ht => hp.trans_le (H.closure_history hz t ht)⟩

theorem recover_future (hz : z ∈ closure R.future) (hp : 0 < R.Θ z)
    (ht : 0 < z.1) : z ∈ R.future :=
  ⟨H.recover hz hp,ht⟩

theorem future_edge (hz : z ∈ frontier R.future) (ht : 0 < z.1) : R.Θ z = 0 := by
  have hne : z ∉ R.future := by
    rw [← H.future_open.interior_eq]
    exact hz.2
  exact (closure_factor hz.1).eq_or_lt.elim Eq.symm fun hp =>
    (hne (H.recover_future hz.1 hp ht)).elim

theorem cap (hz : z ∈ closure R.future) (ht : z.1 = π) : R.Θ z = 0 := by
  rcases (closure_factor hz).eq_or_lt with h|h
  · exact h.symm
  have hm := H.recover hz h
  exact ((H.history_pos hm).before_cap hm.1 hm.2).ne ht |>.elim

end LocalComparison
end Vacuum.Global.Cylinder.Reduced
