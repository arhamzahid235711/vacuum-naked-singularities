module

public import Vacuum.Global.VerticalPast

/-!
# A compact tube around a strict vertical history

The complete history is stable under perturbations of the endpoint
whenever an open condition holds along it. Applying this to the sign
of the vertical derivative identifies the historical levels locally
with ordinary superlevels, which is needed at lateral top points.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder

variable {W : Type*} [TopologicalSpace W] {z : ℝ × W} {Θ F : ℝ × W → ℝ}
    {K : Set W} {C c : ℝ}

theorem tube {O : Set (ℝ × W)} (ho : IsOpen O)
    (hz : ∀ t ∈ Icc 0 z.1, (t,z.2) ∈ O) (ht : 0 ≤ z.1) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc 0 y.1, (t,y.2) ∈ O := by
  have hsub : Icc (0:ℝ) 1 ×ˢ ({z} : Set (ℝ × W)) ⊆
      (fun p : ℝ × (ℝ × W) => column p.2 p.1) ⁻¹' O := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    change y = z at hy
    subst y
    exact hz _ ⟨mul_nonneg ha.1 ht,mul_le_of_le_one_left ht ha.2⟩
  obtain ⟨_,V,_,hv,ha,hb,h⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (ho.preimage column_cont) hsub
  filter_upwards [hv.mem_nhds (hb (mem_singleton z))] with y hy
  intro t he
  have hy0 : 0 ≤ y.1 := he.1.trans he.2
  have hall (a : ℝ) (ha' : a ∈ Icc (0:ℝ) 1) : column y a ∈ O := @h (a,y) ⟨ha ha',hy⟩
  rcases hy0.eq_or_lt with hzero|hp
  · have ht0 : t = 0 := le_antisymm (he.2.trans_eq hzero.symm) he.1
    simpa [column,ht0] using hall 0 (left_mem_Icc.mpr zero_le_one)
  have hj := hall (t/y.1) ⟨div_nonneg he.1 hp.le,(div_le_one hp).mpr he.2⟩
  simpa only [column,div_mul_cancel₀ t hp.ne'] using hj

theorem positive_nhds (hΘ : Continuous Θ) (hz : Positive Θ z) (ht : 0 ≤ z.1) :
    ∀ᶠ y in 𝓝 z, Positive Θ y :=
  tube (isOpen_lt continuous_const hΘ) hz ht

def weight (C : ℝ) (Θ : ℝ × W → ℝ) (z : ℝ × W) : ℝ :=
  exp (-C*z.1) * Θ z

theorem weight_cont (hΘ : Continuous Θ) : Continuous (weight C Θ) :=
  (continuous_const.mul continuous_fst).rexp.mul hΘ

omit [TopologicalSpace W] in
theorem weight_pos : 0 < weight C Θ z ↔ 0 < Θ z :=
  mul_pos_iff_of_pos_left (exp_pos _)

omit [TopologicalSpace W] in
theorem positive_weight : Positive (weight C Θ) z ↔ Positive Θ z :=
  forall_congr' fun _ => forall_congr' fun _ => weight_pos

/-- The measured vertical derivative. It is sufficient to have the
derivative through the two faces in an extended time chart. -/
def Vertical (Θ F : ℝ × W → ℝ) (z : ℝ × W) : Prop :=
  HasDerivAt (fun t => Θ (t,z.2)) (F z) z.1

theorem anti_history (hΘ : Continuous Θ)
    (hv : ∀ t ∈ Icc 0 z.1, Vertical Θ F (t,z.2))
    (hn : ∀ t ∈ Icc 0 z.1, F (t,z.2) < 0) :
    StrictAntiOn (fun t => Θ (t,z.2)) (Icc 0 z.1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (hΘ.comp (continuous_id.prodMk continuous_const)).continuousOn ?_
  intro t he
  exact (hv t (interior_subset he)).deriv.trans_lt (hn t (interior_subset he))

theorem weight_history (hC : 0 ≤ C) (hz : 0 ≤ z.1) (hΘ : Continuous Θ)
    (hv : ∀ t ∈ Icc 0 z.1, Vertical Θ F (t,z.2))
    (hn : ∀ t ∈ Icc 0 z.1, F (t,z.2) < 0)
    (hp : 0 < Θ z) :
    Above (weight C Θ) (weight C Θ z) z := by
  intro t ht
  have hle : Θ z ≤ Θ (t,z.2) :=
    (anti_history (z := z) hΘ hv hn).antitoneOn ht (right_mem_Icc.mpr hz) ht.2
  have he : exp (-C*z.1) ≤ exp (-C*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hC))
  exact mul_le_mul he hle hp.le (exp_pos _).le

theorem level_iff_near (hC : 0 ≤ C) (hc : 0 < c) (hΘ : Continuous Θ)
    (hF : Continuous F) (hv : ∀ x ∈ full K, Vertical Θ F x)
    (hz : z ∈ full K) (hn : ∀ t ∈ Icc 0 z.1, F (t,z.2) < 0) :
    ∀ᶠ y in 𝓝 z, y ∈ full K → (y ∈ level K (weight C Θ) c ↔ c ≤ weight C Θ y) := by
  filter_upwards [tube (z := z) (isOpen_lt hF continuous_const) hn hz.1.1] with y hy
  intro he
  refine ⟨level_value,fun hj => ⟨he,?_⟩⟩
  have hp : 0 < Θ y := weight_pos.mp (hc.trans_le hj)
  exact fun t ht => hj.trans
    (weight_history hC he.1.1 hΘ (fun _ hs => hv _ (along he hs)) hy hp t ht)

end Vacuum.Global.Cylinder
