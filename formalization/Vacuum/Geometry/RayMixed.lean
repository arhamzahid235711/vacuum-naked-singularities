module

public import Vacuum.Geometry.RayMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
From the volume source and a same-side starting average, or a
vanishing front trace, to the mixed norm with the actual optical
weight differentiated inside every conormal word.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter
open scoped Topology

variable {r : SignedRay} {f : Scalar} {R σ A B c : ℝ} {n : ℕ} {S K : Set Vec}

namespace SignedRay

theorem smooth.weighted_integrable (h : r.smooth n R f) (hr : 0 ≤ R) (hv : 0 < r.v)
    (hs : -1 < σ) : IntegrableOn (fun t => weightedSum n σ (normal f) (r.point t)) (Icc 0 R) := by
  apply IntegrableOn.congr_fun ((h.normal_integrable hr hs).div_const (r.v^σ)) _ measurableSet_Icc
  intro t ht
  simp only [weightedSum,to_ratio hv ht.1]
  ring

theorem smooth.input_integral (h : r.smooth n R f) (hr : 0 ≤ R) (hv : 0 < r.v)
    (hs : -1 < σ) (A B : ℝ) :
    (∫ t in Icc 0 R, transportInput n σ A B f (r.point t)) =
    A * r.weightedCost R σ n (normal f) + B * r.cost R 0 n f := by
  have hu : ContinuousOn (fun t => sumSq n f (r.point t)) (Icc 0 R) := by
    intro t ht
    exact ((sumSq_cont ((h t ht).of_le (Nat.cast_le.mpr (Nat.le_succ n)))).comp
      r.point_continuous.continuousAt).continuousWithinAt
  unfold transportInput
  rw [integral_add ((h.weighted_integrable hr hv hs).const_mul _)
    ((hu.integrableOn_compact isCompact_Icc).const_mul _),integral_const_mul,integral_const_mul]
  simp only [weightedSum,weightedCost,cost,Real.rpow_zero,one_mul]

end SignedRay

def Attains (S : Set Vec) (F : Vec → ℝ) (L : ℝ) :=
  ∃ G, MixedHigh G L ∧ ∀ᵐ x ∂volume.restrict S, F x ≤ G x

theorem RayDomain.transport (h : RayDomain n S f) (hr : Reached S c) (hs : -1 < σ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {F : Vec → ℝ}
    (hh : ∀ r : SignedRay, ∀ R ∈ Icc c 2, ∀ t ∈ Ioc 0 R,
      MapsTo r.point (Icc 0 R) S → r.smooth n R f → Annular (r.point t) →
      F (r.point t) ≤ A * r.weightedCost R σ n (normal f) + B * r.cost R 0 n f) :
    Attains S F (A * (∫ x in S, weightedSum n σ (normal f) x) + B * (∫ x in S, sumSq n f x)) := by
  rw [← h.input_integral hs A B]
  refine ⟨_,hr.dominate h.compact.measurableSet (h.input_measurable σ A B)
    (fun x _ => transport_nonneg n σ ha hb f x) (h.input_integrable hs A B) ?_⟩
  intro r R hR t ht hmap
  have ht' := Ioc_subset_Icc_self ht
  have hn : r.point t 0 ≠ 0 :=
    abs_pos.mp (by rw [r.point_size ht.1.le]; exact ht.1)
  have hm := h.annulus _ (hmap ht') hn
  have hu : r.smooth n R f := fun _ hy => h.smooth _ (hmap hy)
  rw [hu.input_integral (ht'.1.trans ht.2) hm.inside.2 hs]
  exact hh r R hR t ht hmap hu hm

theorem incoming_mixed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hc' : 0 < c) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {S : Set Vec} {f : Scalar}, S ⊆ K →
      RayDomain n S f → Reached S c →
      Attains S (sumSq n (fun y => radial (1/6) y * f y))
        (A * (∫ x in S, weightedSum n (4/3) (normal f) x) + B * (∫ x in S, sumSq n f x)) := by
  obtain ⟨H,hH,hh⟩ := SignedRay.scaled_incoming n hc hk
  have hp := productConstant_nonneg n
  refine ⟨H*48*productConstant n,H*(8/c),by positivity,by positivity,?_⟩
  intro S f hs h hr
  apply h.transport hr (by norm_num) (by positivity) (by positivity)
  intro r R hR t ht hmap hu hm
  have hi := Ioc_subset_Icc_self ht
  apply (hh hu (hc'.trans_le hR.1) hR.2 hi (hs (hmap hi)) hm).trans
  have hv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hc' hR.1
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv
    (r.cost_nonneg R 0 n f)) hH]

theorem outgoing_mixed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {S : Set Vec} {f : Scalar}, S ⊆ K →
      RayDomain n S f → Reached S 0 →
      (∀ x ∈ S, x 0 = 0 → ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = 0) →
      Attains S (sumSq n (fun y => radial (-(3/4)) y * f y))
        (A * (∫ x in S, weightedSum n (-(1/2)) (normal f) x)) := by
  obtain ⟨H,hH,hh⟩ := SignedRay.scaled_outgoing n hc hk
  refine ⟨H,hH,?_⟩
  intro S f hs h hr hz
  rw [← add_zero (H * _),← zero_mul (∫ x in S, sumSq n f x)]
  apply h.transport hr (by norm_num) hH le_rfl
  intro r R hR t ht hmap hu hm
  rw [zero_mul,add_zero]
  exact hh hu ht (hs (hmap (Ioc_subset_Icc_self ht))) hm
    (hz _ (hmap (left_mem_Icc.mpr hR.1)) r.point_zero)

end Vacuum.Geometry.Spin.Spherical.Calc
