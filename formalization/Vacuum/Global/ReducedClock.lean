module

public import Vacuum.Global.VerticalTube

/-!
# The sign along every established history

The assumptions here concern only the reduced conformal fields and
the model. The physical identity of the fields is a separate, local
condition. This separation matters for data added outside the ball.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder

/-- The base is closed. Its edge is characterized by Θ=0. -/
structure Reduced (W : Type*) [TopologicalSpace W] where
  K : Set W
  compact : IsCompact K
  H : W → ℝ
  Θ : ℝ × W → ℝ
  F : ℝ × W → ℝ
  s : ℝ × W → ℝ
  d : ℝ
  margin : Margin K H d
  near : Near K H d Θ F s
  cont : Continuous Θ
  slope : Continuous F
  scalar : Continuous s
  vertical : ∀ z ∈ full K, Vertical Θ F z
  base : ∀ x ∈ K, 0 < Θ (0,x) ↔ x ∈ interior K

namespace Reduced
variable {W : Type*} [TopologicalSpace W] (R : Reduced W)

/-- At a genuine point use any frame. The physical consequence needed
for the clock sign is just one pair of metric contractions. -/
def PairAt (z : ℝ × W) : Prop :=
  ∃ (g : Bilinear4) (U Y : R4), FactorPair g U Y (R.Θ z) (R.s z) ∧ g U Y = R.F z

def history (z : ℝ × W) : Prop := ∀ t ∈ Icc 0 z.1, R.PairAt (t,z.2)

theorem scalar_upper : ∃ S : ℝ, 0 ≤ S ∧ ∀ z ∈ full R.K, R.s z ≤ S := by
  have hc : IsCompact (full R.K) := isCompact_Icc.prod R.compact
  obtain ⟨S,h⟩ := hc.bddAbove_image R.scalar.continuousOn
  exact ⟨max 0 S,le_max_left _ _, fun _ hz =>
    (h (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

variable {R} {z : ℝ × W}

theorem PairAt.no_zero (h : R.PairAt z) (hz : z ∈ full R.K)
    (hp : 0 < R.Θ z) : R.F z ≠ 0 := by
  obtain ⟨g,U,Y,hg,he⟩ := h
  intro hf
  have hs := R.margin.critical R.near hz hp.le
    (by rw [hf,abs_zero]; exact R.margin.positive.le)
  exact hg.noncritical hp hs (he.trans hf)

theorem history.sign (h : R.history z) (hz : z ∈ full R.K) (hp : Positive R.Θ z) :
    ∀ t ∈ Icc 0 z.1, R.F (t,z.2) < 0 := by
  intro t ht
  by_contra! hn
  have hcont : Continuous (fun r : ℝ => R.F (r,z.2)) :=
    R.slope.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.1 hcont.continuousOn
    (show (0:ℝ) ∈ Icc (R.F (0,z.2)) (R.F (t,z.2)) from
      ⟨(R.margin.low R.near hz.2).le, hn⟩)
  have hr' : r ∈ Icc 0 z.1 := ⟨hr.1,hr.2.trans ht.2⟩
  exact (h r hr').no_zero (along hz hr') (hp r hr') he

theorem history.before_cap (h : R.history z) (hz : z ∈ full R.K)
    (hp : Positive R.Θ z) : z.1 < π := by
  have he : R.F z < 0 := h.sign hz hp _ (right_mem_Icc.mpr hz.1.1)
  refine hz.1.2.lt_of_ne fun ht => ?_
  have hcap : 0 < R.F (π,z.2) := R.margin.high R.near hz.2
  rw [← ht] at hcap
  exact he.not_ge hcap.le

theorem history.gap (h : R.history z) (hz : z ∈ full R.K) (hp : Positive R.Θ z) :
    R.s z ≤ 0 ∨ R.F z ≤ -R.d := by
  rcases le_or_gt (R.F z) (-R.d) with he|he
  · exact Or.inr he
  have hf : R.F z < 0 := h.sign hz hp _ (right_mem_Icc.mpr hz.1.1)
  refine Or.inl (R.margin.critical R.near hz (hp _ (right_mem_Icc.mpr hz.1.1)).le ?_).le
  exact abs_le.mpr ⟨he.le,hf.le.trans R.margin.positive.le⟩

theorem history.in_full_interior (h : R.history z) (hz : z ∈ full R.K)
    (hp : Positive R.Θ z) (ht : 0 < z.1) :
    z ∈ interior (full R.K) := by
  have hx : z.2 ∈ interior R.K :=
    (R.base _ hz.2).mp (hp 0 (left_mem_Icc.mpr hz.1.1))
  rw [full,interior_prod_eq,interior_Icc]
  exact ⟨⟨ht,h.before_cap hz hp⟩,hx⟩

theorem history.level_near (h : R.history z) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hz : z ∈ level R.K (weight C R.Θ) c) (ht : 0 < z.1) :
    ∀ᶠ y in 𝓝 z, c ≤ weight C R.Θ y → y ∈ level R.K (weight C R.Θ) c := by
  have hp : Positive R.Θ z :=
    positive_weight.mp (show Positive (weight C R.Θ) z from fun _ ha => hc.trans_le (hz.2 _ ha))
  filter_upwards [level_iff_near hC hc R.cont R.slope R.vertical hz.1 (h.sign hz.1 hp),
    mem_interior_iff_mem_nhds.mp (h.in_full_interior hz.1 hp ht)] with y hy he
  exact (hy he).mpr

end Reduced
end Vacuum.Global.Cylinder
