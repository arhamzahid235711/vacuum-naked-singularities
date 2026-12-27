module

public import Vacuum.Cap.BaseCone

/-! The positive part of the lower flux can be estimated on
the unit squares alone. Wedge faces themselves are computed on
the larger squares with the angular partition of unity. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology

variable {P Q : Face} {x : Vec} {a b s : ℝ}

theorem invert_differential (hx : angles x ∈ punctured) (a : Vec) :
    D (D a changeChart x) changeChart (changeChart x) = a := by
  have hh : changeChart ∘ changeChart =ᶠ[𝓝 x] id := by
    filter_upwards [angles.continuous.continuousAt.eventually
      (punctured_open.eventually_mem hx)] with y hy
    exact chart_reverse hy
  have ht : angles (changeChart x) ∈ punctured := by
    rw [change_angles]
    exact invert_mem hx
  rw [← D_comp _ ((chart_smooth ht 1).differentiableAt one_ne_zero)
    ((chart_smooth hx 1).differentiableAt one_ne_zero),D_congr hh]
  simp [D]

theorem reverse_isometry {M N : Lorentz} (hx : angles x ∈ punctured)
    (h : M.IsometryAt N changeChart x) :
    N.IsometryAt M changeChart (changeChart x) := by
  have ht : angles (changeChart x) ∈ punctured := by
    rw [change_angles]
    exact invert_mem hx
  refine ⟨h.target,by rw [chart_reverse hx]; exact h.domain,chart_smooth ht 2,?_⟩
  have hr : ∀ᶠ y in 𝓝 (changeChart x), ∀ a b, N.g (changeChart (changeChart y))
       (D a changeChart (changeChart y)) (D b changeChart (changeChart y)) =
         M.g (changeChart y) a b := by
    have hc := (chart_smooth ht 1).continuousAt
    rw [ContinuousAt,chart_reverse hx] at hc
    exact hc.eventually h.metric
  filter_upwards [hr,angles.continuous.continuousAt.eventually
    (punctured_open.eventually_mem ht)] with y hy hz
  intro a b
  rw [← hy,invert_differential hz,invert_differential hz,chart_reverse hz]

theorem sloped_change (hx : angles x ∈ punctured) (s : ℝ) (a : Vec) :
    sloped s (D a changeChart x) = sloped s a := by
  rw [chart_derivative hx]
  simp [sloped_apply,axial,injection,inject,place]

def chartBound (K : ℝ) : Prop := ∀ x ∈ window 0 (1/5) ∩ collar,
  |(fderiv ℝ changeChart x).det| ≤ K

theorem bounded_charts : ∃ K : ℝ, 1 ≤ K ∧ chartBound K := by
  have hc : IsCompact (window 0 (1/5) ∩ collar) :=
    (Wedge.ratio.strip_compact ..).inter_right collar_closed
  have hd : ContinuousOn (fun y => (fderiv ℝ changeChart y).det)
      (window 0 (1/5) ∩ collar) :=
    fun y hy => (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((chart_smooth (collar_point hy.2) 1).continuousAt_fderiv
        (by norm_num))).continuousWithinAt
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hd
  exact ⟨max 1 K,le_max_left ..,fun y hy => (hK y hy).trans (le_max_right ..)⟩

theorem outside_change (hx : x ∉ unitSquare) :
    changeChart x ∈ unitSquare := by
  rcases cover (angles x) with h|⟨_,h⟩
  · exact (hx h).elim
  change angles (changeChart x) ∈ disk
  rwa [change_angles]

theorem outside_zero (hx : x ∉ unitSquare) (hy : x ∉ collar) : partition x = 0 := by
  have hg := outer_off hy
  rw [outerWeight,indicator_of_mem (show x ∈ unitSquareᶜ from hx)] at hg
  exact hg

namespace Face

def angularFlux (P : Face) (C : Cutoff) (A : Multiplier) (s : ℝ) (x : Vec) :=
  P.M.volumeDensity x * sloped s (P.measured C A x)

def located (P : Face) (C : Cutoff) (A : Multiplier) (s : ℝ) (x : Vec) :=
  partition x * P.angularFlux C A s x

theorem OnOverlap.north (h : P.OnOverlap Q x) (C : Cutoff) (A : Multiplier) (s : ℝ) :
    P.angularFlux C A s x =
      |(fderiv ℝ changeChart x).det| * Q.angularFlux C A s (changeChart x) := by
  unfold angularFlux
  rw [h.primary.overlap.isometry.volume_change,h.measured_transfer C A,
    sloped_change h.primary.point,mul_assoc]

theorem OnOverlap.south (h : P.OnOverlap Q (changeChart x)) (hx : angles x ∈ punctured)
    (C : Cutoff) (A : Multiplier) (s : ℝ) :
    Q.angularFlux C A s x =
      |(fderiv ℝ changeChart x).det| * P.angularFlux C A s (changeChart x) := by
  have ht := h.measured_transfer C A
  rw [chart_reverse hx] at ht
  have hi := reverse_isometry h.primary.point h.primary.overlap.isometry
  rw [chart_reverse hx] at hi
  unfold angularFlux
  rw [hi.volume_change,ht,sloped_change h.primary.point,mul_assoc]

end Face

theorem localization {f g : Vec → ℝ} {r K : ℝ} (hk : 1 ≤ K) (hK : chartBound K)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : b ≤ 1/5) (hx : x ∈ window a b)
    (hn : x ∈ RatioBand.strip a b → f x ≤ r)
    (hs : changeChart x ∈ RatioBand.strip a b → g (changeChart x) ≤ r)
    (ht : x ∈ collar → f x = |(fderiv ℝ changeChart x).det| * g (changeChart x)) :
    partition x * f x ≤ K * r := by
  have hp := mul_nonneg (zero_le_one.trans hk) hr
  by_cases hu : x ∈ unitSquare
  · have hf := (hn ((window_square a b).subset ⟨hu,hx⟩)).trans (le_mul_of_one_le_left hr hk)
    exact (mul_le_mul_of_nonneg_left hf (partition_range x).1).trans
      (mul_le_of_le_one_left hp (partition_range x).2)
  by_cases hc : x ∈ collar
  · have ht' : AngularBox (base a) (top b) := ⟨rfl,rfl,rfl,rfl⟩
    have hg : changeChart x ∈ window a b := (ht'.change_strip (r:=Wedge.ratio) ⟨hx,hc⟩).1
    have he := hs ((window_square a b).subset ⟨outside_change hu,hg⟩)
    have hv := hK x ⟨window_mono ha hb hx,hc⟩
    rw [ht hc]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hv hr)) (partition_range x).1).trans
      (mul_le_of_le_one_left hp (partition_range x).2)
  rw [outside_zero hu hc,zero_mul]
  exact hp

theorem Windows.localized (h : Windows P Q a b)
    {r K : ℝ} (hk : 1 ≤ K) (hK : chartBound K) (hr : 0 ≤ r) (hb : b ≤ 1/5)
    (C : Cutoff) (A : Multiplier) (hs : x 0/x 1 = a) (hx : x ∈ window a b)
    (hl : ∀ y ∈ RatioBand.strip a b, y 0/y 1 = a → P.angularFlux C A a y ≤ r)
    (hu : ∀ y ∈ RatioBand.strip a b, y 0/y 1 = a → Q.angularFlux C A a y ≤ r) :
    P.located C A a x ≤ K * r ∧ Q.located C A a x ≤ K * r := by
  have ht : changeChart x 0 / changeChart x 1 = a := by rwa [change_u,change_v]
  constructor
  · exact localization hk hK hr h.positive.le hb hx
      (fun hy => hl x hy hs) (fun hy => hu _ hy ht)
      (fun hc => (h.overlap ⟨hx,hc⟩).north C A a)
  exact localization hk hK hr h.positive.le hb hx
    (fun hy => hu x hy hs) (fun hy => hl _ hy ht)
    (fun hc => (h.overlap (h.primary.box.change_strip ⟨hx,hc⟩)).south (collar_point hc) C A a)

end Vacuum.Cap.Comparison
