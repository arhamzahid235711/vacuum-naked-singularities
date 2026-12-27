module

public import Vacuum.Band.Interpolation
public import Vacuum.Analysis.LocalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Joint and generatorwise control of the entire differential

The fields may themselves be first derivatives. In particular the bound
on the derivative here applies to *all* mixed and angular components of
the second derivative when the field is a first jet.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology MeasureTheory

namespace Vacuum.Band

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure GraphLimit (l : Filter ι) (K : Set X) (A L σ : ℝ)
    (d : ι → X → ℝ) (c : X → ℝ) (J : ι → ℝ × X → E) (F : ℝ × X → E) : Prop where
  compact : IsCompact K
  ref : PowerBound K A L σ c F
  app : ∀ᶠ i in l, PowerBound K A L σ (d i) (J i)
  smooth : ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ 1 (J i) z
  shift : TendstoUniformlyOn d c l K
  off : OffGraph l K c J F
  derivative : OffGraph l K c (fun i => fderiv ℝ (J i)) (fderiv ℝ F)

variable {l : Filter ι} {K : Set X} {A L σ p : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {F : ℝ × X → E} {J : ι → ℝ × X → E}

namespace GraphLimit

theorem uniform (h : GraphLimit l K A L σ d c J F) :
    TendstoUniformlyOn J F l (cylinder K) := h.ref.uniform h.app h.off

theorem holder (h : GraphLimit l K A L σ d c J F) {β : ℝ} (hb : 0 < β) (hs : β < σ) :
    StrongHolder l (cylinder K) β J F := h.ref.strong h.app h.off hb hs

theorem regular (h : GraphLimit l K A L σ d c J F) :
    ∀ᶠ i in l, ContinuousOn (fderiv ℝ (J i)) (cylinder K) := by
  filter_upwards [h.smooth] with i hi z hz
  exact ((hi z hz).continuousAt_fderiv (by simp)).continuousWithinAt

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X]

/-- Differentiability off the front and the classical power envelope
give the strong bound with the supremum outside the integrals. -/
theorem rays (h : GraphLimit l K A L σ d c J F)
    (hp : 1 ≤ p) (hσ : 0 < 1 - p * (1 - σ)) :
    MovingCut.RayLimit l (Icc 0 1) p
      (fun i (x : ↥K) t => fderiv ℝ (J i) (t,x.val))
      (fun (x : ↥K) t => fderiv ℝ F (t,x.val)) := by
  apply MovingCut.strong measurableSet_Icc isCompact_Icc.measure_ne_top hp hσ
    h.ref.nonneg zero_lt_one (c := fun i x => d i x.val) (d := fun x => c x.val)
  · filter_upwards [h.app] with i hi x t ht hne _
    simpa only [Real.dist_eq] using hi.bound (t,x.val) ⟨ht,x.property⟩ hne
  · intro x t ht hne _
    simpa only [Real.dist_eq] using h.ref.bound (t,x.val) ⟨ht,x.property⟩ hne
  · refine Eventually.of_forall ?_
    intro i x
    exact (((measurable_fderiv ℝ (J i)).sub (measurable_fderiv ℝ F)).norm.comp
      measurable_prodMk_right).aemeasurable
  · intro r hr
    filter_upwards [tendstoUniformlyOn_iff.mp h.shift r hr] with i hi x
    simpa only [Real.dist_eq,abs_sub_comm (c x.val)] using hi x.val x.property
  · intro r hr ε he
    filter_upwards [tendstoUniformlyOn_iff.mp (h.derivative r hr) ε he] with i hi x t ht hs
    rw [← dist_eq_norm,dist_comm]
    exact (hi (t,x.val) ⟨⟨ht,x.property⟩,by simpa [Real.dist_eq] using hs⟩).le

end GraphLimit
end Vacuum.Band
