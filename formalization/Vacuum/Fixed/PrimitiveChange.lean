module

public import Vacuum.Fixed.TransportSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Change of variables at the bottom two orders

The primitive comparison needs continuity at the endpoints and
a lower bound for the derivative only on the open interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Vacuum.Fixed.Zonal.Change
open Meridian

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ x in (-1:ℝ)..t, f x

variable {m k : ℕ} {a : Axis k} {p w : Fields k} {b f g : ℝ → ℝ}

theorem primitive_cont (hf : ContinuousOn f heights) :
    ContinuousOn (primitive f) heights := by
  have hu : IntegrableOn f (uIcc (-1) 1) volume := by
    rw [uIcc_of_le ordered]
    exact hf.integrableOn_Icc
  simpa only [heights,primitive,uIcc_of_le ordered] using! intervalIntegral.continuousOn_primitive_interval hu

theorem primitive_deriv (hf : ContinuousOn f heights) {t : ℝ} (ht : t ∈ strip) :
    HasDerivAt (primitive f) (f t) t := by
  have hs : ContinuousOn f strip := hf.mono Ioo_subset_Icc_self
  have hu : ContinuousOn f (Icc (-1) t) := hf.mono (Icc_subset_Icc_right ht.2.le)
  exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable_of_Icc ht.1.le)
    (hs.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hs.continuousAt (isOpen_Ioo.mem_nhds ht))

structure SlopeMap (F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F heights
  maps : MapsTo F heights heights
  south : F (-1) = -1
  north : F 1 = 1
  regular : ∀ t ∈ strip, DifferentiableAt ℝ F t
  slope : ∀ t ∈ strip, 1/4 ≤ deriv F t

namespace SlopeMap
variable {F : ℝ → ℝ} (h : SlopeMap F)
include h

theorem integral (hf : Continuous f) (hn : ∀ t ∈ heights, 0 ≤ f t)
    (hg : ContinuousOn g heights) (hb : ∀ t ∈ heights, g t ≤ 9*f (F t)) :
    (∫ t in (-1:ℝ)..1, g t) ≤ 36*∫ t in (-1:ℝ)..1, f t := by
  let P (t : ℝ) := 36*primitive f (F t)-primitive g t
  let P₁ (t : ℝ) := 36*(f (F t)*deriv F t)-g t
  have hp : ContinuousOn P heights :=
    (((primitive_cont hf.continuousOn).comp h.cont h.maps).const_mul _).sub (primitive_cont hg)
  have hd (t) (ht : t ∈ strip) : HasDerivAt P (P₁ t) t := by
    have he : HasDerivAt (primitive f) (f (F t)) (F t) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
    exact ((he.comp t (h.regular t ht).hasDerivAt).const_mul 36).fun_sub (primitive_deriv hg ht)
  have hi : interior heights = strip := interior_Icc
  have hm : MonotoneOn P heights := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := P₁) (convex_Icc _ _) hp ?_ ?_
    · rw [hi]
      exact fun t ht => (hd _ ht).hasDerivWithinAt
    rw [hi]
    intro t ht
    have hw := Ioo_subset_Icc_self ht
    have hu := mul_le_mul_of_nonneg_left (h.slope t ht) (hn _ (h.maps hw))
    unfold P₁
    linarith only [hu,hb t hw]
  have he := hm (left_mem_Icc.mpr ordered) (right_mem_Icc.mpr ordered) ordered
  simp only [P,primitive,h.north,h.south,intervalIntegral.integral_same,
    mul_zero,sub_zero] at he
  exact sub_nonneg.mp he

theorem l2 (hf : Test f) : pair (f ∘ F) (f ∘ F) ≤ 36*pair f f := by
  have hc := hf.smooth.continuous.comp_continuousOn h.cont
  have he := h.integral (f := fun t => f t*f t)
    (hf.smooth.continuous.mul hf.smooth.continuous) (fun _ _ => mul_self_nonneg _)
    (hc.fun_mul hc) (fun t _ => le_mul_of_one_le_left (mul_self_nonneg _) (by norm_num))
  unfold pair
  rw [mul_left_comm (36:ℝ)]
  exact mul_le_mul_of_nonneg_left he area_pos.le

end SlopeMap

namespace Symbol
variable (h : Symbol m a p w b)
include h

theorem map : SlopeMap a.F :=
  ⟨a.cont,a.maps,Axis.left_endpoint h.north,h.north,a.regular,h.slope⟩

theorem integral (hf : Continuous f) (hn : ∀ t ∈ heights, 0 ≤ f t)
    (hg : ContinuousOn g heights) (hb : ∀ t ∈ heights, g t ≤ 9*f (a.F t)) :
    (∫ t in (-1:ℝ)..1, g t) ≤ 36*∫ t in (-1:ℝ)..1, f t :=
  h.map.integral hf hn hg hb

theorem l2 (hf : Test f) : pair (along k f a) (along k f a) ≤ 36*pair f f :=
  h.map.l2 hf

end Symbol
end Vacuum.Fixed.Zonal.Change
