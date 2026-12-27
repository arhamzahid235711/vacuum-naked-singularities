module

public import Vacuum.Geometry.CrossWords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Propagation from an actual initial graph or a family of starting
points with a common mixed majorant. No uniform lower bound on
the width is required for this estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Filter

def Anchored (S : Set Vec) (F : Vec → ℝ) (A : ℝ) :=
  ∃ G, MixedHigh G A ∧ ∀ᵐ x ∂volume.restrict S,
    ∃ a ≤ x 0, MapsTo (incomingLine x) (Icc a (x 0)) S ∧ F (incomingLine x a) ≤ G x

def crossRate (n : ℕ) := 2 * crossFactor * productConstant n

theorem crossRate_nonneg (n : ℕ) : 0 ≤ crossRate n :=
  mul_nonneg (mul_nonneg (by norm_num) cross_pos.le) (productConstant_nonneg _)

variable {S : Set Vec} {F J : Vec → ℝ} {A B c : ℝ} {n : ℕ} {f : Scalar}

theorem Anchored.graph (a : RayLabels → ℝ) (P : RayLabels → ℝ)
    (hm : Measurable P) (hn : ∀ w, 0 ≤ P w) (hi : Integrable P volume) (ha : (∫ w, P w) ≤ A)
    (hh : ∀ᵐ x ∂volume.restrict S, let w := (separate x).2
      a w ≤ x 0 ∧ MapsTo (incomingLine x) (Icc (a w) (x 0)) S ∧
        F (incomingLine x (a w)) ≤ P w) : Anchored S F A := by
  have h := MixedHigh.label hm hn hi
  obtain ⟨H,hu,hv,hw⟩ := h.slices
  exact ⟨_,⟨h.measurable,h.nonneg,H,hu,hv.trans ha,hw⟩,hh.mono fun x hx => ⟨_,hx⟩⟩

theorem Anchored.compare (h : Anchored S F A) (hc : 0 ≤ c) (hl : ∀ x ∈ S, J x ≤ c * F x) :
    Anchored S J (c*A) := by
  obtain ⟨G,hg,ha⟩ := h
  refine ⟨_,hg.scale hc,?_⟩
  filter_upwards [ha] with x hx
  obtain ⟨a,h₀,h₁,h₂⟩ := hx
  exact ⟨a,h₀,h₁,(hl _ (h₁ (left_mem_Icc.mpr h₀))).trans (mul_le_mul_of_nonneg_left h₂ hc)⟩

theorem Anchored.lower (h : Anchored S F A) (hl : ∀ x ∈ S, J x ≤ F x) : Anchored S J A := by
  simpa only [one_mul] using h.compare (J:=J) zero_le_one
    (fun x hx => (hl x hx).trans_eq (one_mul _).symm)

theorem RayDomain.cross (h : RayDomain n S f) (h₀ : Anchored S (sumSq n f) A) :
    Attains S (sumSq n f)
      (2*A + crossRate n * (∫ x in S, weightedSum n (5/6) (normal f) x)) := by
  obtain ⟨G,hg,ha⟩ := h₀
  have hs := h.compact.measurableSet
  have hi : Integrable (crossWeight S n f) volume :=
    (h.source_integrable (by norm_num : (-1:ℝ)<5/6)).integrable_indicator hs
  have hm : Measurable (crossWeight S n f) := by
    unfold crossWeight weightedSum
    rw [indicator_mul]
    exact ((mag_measurable _).indicator hs).mul (masked_measurable hs h.source_cont)
  have ht := across_mixed hm (crossWeight_nonneg S n f) hi
  have he : (∫ x, crossWeight S n f x) = ∫ x in S, weightedSum n (5/6) (normal f) x :=
    integral_indicator hs
  rw [he] at ht
  refine ⟨_,(hg.scale (by norm_num : (0:ℝ) ≤ 2)).add (ht.scale (crossRate_nonneg _)),?_⟩
  filter_upwards [ha,ae_restrict_of_ae (fiber_integrable hi)] with x hx hv
  obtain ⟨a,ha,hh,hb⟩ := hx
  have hh' (I : List Slot) (hi : I ∈ bundle n) := h.cross_word ha hh hv ((mem_bundle _ _).mp hi)
  apply (Finset.sum_le_sum hh').trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (le_of_eq (by unfold crossRate productConstant; ring))

end Vacuum.Geometry.Spin.Spherical.Calc
