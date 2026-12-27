module

public import Vacuum.Repair.ClassicalBounds

/-!
# A single quantitative energy rate for all controlled pairs of solutions
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {f : State ι → ℝ} {r K c T R : ℝ} {p : Space}
    {z : Event} {U V : Column ι} {L : Law ι r}

def slopeBound (r K : ℝ) (f : State ι → ℝ) : Prop :=
  ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → |f u-f v| ≤ K * ‖u-v‖

lemma Coeff.slope (h : Coeff r f) : ∀ᶠ K : ℝ in atTop, slopeBound r K f := by
  obtain ⟨C,_,hc⟩ := h.lip
  filter_upwards [eventually_ge_atTop C] with K hK
  exact fun u v hu hv => (hc _ _ hu hv).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

lemma Coeff.bounded_above (h : Coeff r f) :
    ∀ᶠ K : ℝ in atTop, ∀ u, ‖u‖ ≤ r → |f u| ≤ K := by
  obtain ⟨C,_,hc⟩ := h.bounded
  filter_upwards [eventually_ge_atTop C] with K hK
  exact fun u hu => (hc _ hu).trans hK

structure RateBound (L : Law ι r) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  A : ∀ k i j, slopeBound r K (L.A k i j)
  B : ∀ i, slopeBound r K (L.B i)
  D : ∀ k i j u, ‖u‖ ≤ r → |differentiate (L.A k i j) k u| ≤ K

theorem Law.rates (L : Law ι r) : ∃ K, RateBound L K := by
  have ha : ∀ᶠ K : ℝ in atTop, ∀ k i j, slopeBound r K (L.A k i j) :=
    eventually_all.mpr fun k => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => (L.regularA k i j).slope
  have hb : ∀ᶠ K : ℝ in atTop, ∀ i, slopeBound r K (L.B i) :=
    eventually_all.mpr fun i => (L.regularB i).slope
  have hd : ∀ᶠ K : ℝ in atTop, ∀ k i j u, ‖u‖ ≤ r → |differentiate (L.A k i j) k u| ≤ K :=
    eventually_all.mpr fun k => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => ((L.regularA k i j).differentiate k).bounded_above
  obtain ⟨K,hK,hA,hB,hD⟩ := ((eventually_ge_atTop 0).and (ha.and (hb.and hd))).exists
  exact ⟨K,hK,hA,hB,hD⟩

def lowerCost (ι : Type*) [Fintype ι] (r K : ℝ) : ℝ :=
  Fintype.card ι * (Fintype.card Index * (K*r)) + K

lemma RateBound.cost (h : RateBound L K) : K ≤ lowerCost ι r K := by
  have := h.nonneg
  have := L.radius
  exact le_add_of_nonneg_left (by positivity)

lemma RateBound.control (h : RateBound L K) (u : Solves L T p R U) (v : Solves L T p R V)
    (hz : z ∈ cyl T p R) (hv : Level 1 r V z) (i : ι) :
    |remainder (L.freeze U) (U-V) i z| ≤ lowerCost ι r K * ‖evaluate (U-V) z‖ := by
  rw [u.remainder_identity v hz,lowerCost,add_mul]
  apply (abs_add_le ..).trans
  apply add_le_add _ (h.B i _ _ (u.ball z hz) (v.ball z hz))
  rw [mul_assoc (Fintype.card ι : ℝ)]
  apply full_sum_bound
  intro j
  rw [mul_assoc (Fintype.card Index : ℝ)]
  apply full_sum_bound
  intro k
  rw [abs_mul,mul_right_comm K]
  exact mul_le_mul (h.A k i j _ _ (u.ball z hz) (v.ball z hz)) (hv j [k] le_rfl)
    (abs_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _))

lemma RateBound.linear (h : RateBound L K) (hc : 0 ≤ c) (hs : L.transmission c)
    (u : Solves L T p R U) (v : Solves L T p R V)
    (hu : ∀ z ∈ cyl T p R, Level 1 r U z) (hv : ∀ z ∈ cyl T p R, Level 1 r V z) :
    LinearPatch T p R c (lowerCost ι r K) (L.freeze U) (U-V) := by
  refine ⟨fun i z hz => (u.regular i z hz).sub (v.regular i z hz), u.principal,
    fun z hz k i j => L.symmetric k i j _ (u.ball z hz),hc,
    fun z hz => hs _ (u.ball z hz),h.nonneg.trans h.cost,?_,
    fun z hz => h.control u v hz (hv z hz)⟩
  intro z hz k i j
  have hd := (L.regularA k i j).sd_eq (fun i => u.regular i z hz) (u.ball z hz) k
  change |sd k (L.A k i j ∘ evaluate U) z| ≤ _
  rw [hd]
  exact (h.D k i j _ ((hu z hz).step.state L.radius.le)).trans h.cost


end Wave
end Vacuum.Repair
