module

public import Vacuum.Cap.SharedFront
public import Vacuum.Geometry.OrderRestriction

/-!
The unsigned low and mixed inputs to the positive comparison
from the same high shell estimates as the compactness argument.
The retained comparison order is one. Higher orders are kept
separately for the regular geometric constructions.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology MeasureTheory Comparison

variable {M : Lorentz} {E : Tetrad} {a b B ε : ℝ} {n : ℕ}

structure ShellData (M : Lorentz) (E : Tetrad) (ε : ℝ) : Prop where
  point : ∀ x ∈ working, x 0 ≠ 0 →
    geometrySum 1 M E x ≤ ε^2 ∧ weightedLow 1 (W M E) x ≤ ε^2
  bulk : IntegrableOn (curvatureSum 1 (W M E)) working ∧
    (∫ x in working, curvatureSum 1 (W M E) x) ≤ ε^2
  slices : ∃ F, MixedLow F (ε^2) ∧ ∀ᵐ x ∂volume.restrict working,
    Calc.extreme 1 (W M E) x ≤ F (x 1) (x 0)

theorem includes_work (ha : a ≤ 0) (hb : 1/5 ≤ b) : working ⊆ RatioBand.strip a b := by
  intro x hx
  obtain ⟨hv,hs,hz⟩ := RatioBand.strip_iff.mp hx
  exact RatioBand.strip_iff.mpr ⟨hv,⟨ha.trans hs.1,hs.2.trans hb⟩,hz⟩

theorem work_annular {x : Vec} (hx : x ∈ working) (hu : x 0 ≠ 0) : Annular x :=
  RatioBand.annulus (RatioBand.subset (a:=0) (b:=1/5) (by norm_num) (by norm_num) hx) hu

theorem work_ae : ∀ᵐ x ∂volume.restrict working, x ∈ working ∧ x 0 ≠ 0 :=
  (ae_restrict_mem working_measurable).and (ae_restrict_of_ae (Wedge.away 0 0))

theorem bulk_low (h : SmoothPiece M E n (RatioBand.strip a b)) (hn : 1 ≤ n)
    (ha : -1 ≤ a) (hb : b ≤ 1/3) (he : working ⊆ RatioBand.strip a b)
    (hc : (∫ x in RatioBand.strip a b, curvatureSum n (W M E) x) ≤ B) :
    IntegrableOn (curvatureSum 1 (W M E)) working ∧
      (∫ x in working, curvatureSum 1 (W M E) x) ≤ B := by
  have hl : SmoothPiece M E 1 (RatioBand.strip a b) :=
    ⟨h.compact,h.chart,fun x hx => (h.high x hx).of_le (Nat.cast_le.mpr (by omega)),
      fun x hx i => (h.frame_high x hx i).of_le (Nat.cast_le.mpr (by omega))⟩
  have hi := hl.curvature_finite.mono_set he
  refine ⟨hi,?_⟩
  apply le_trans _ hc
  apply (integral_mono_ae hi (h.curvature_finite.mono_set he)
    (work_ae.mono fun _ hx => curvatureSum_mono hn _ (work_annular hx.1 hx.2))).trans
  apply integral_mono_measure (Measure.restrict_mono he le_rfl) _ h.curvature_finite
  filter_upwards [ae_restrict_mem h.compact.measurableSet,ae_restrict_of_ae (Wedge.away 0 0)]
    with x hx hu
  exact curvatureSum_nonneg n _ (RatioBand.annulus (RatioBand.subset ha hb hx) hu)

theorem low_majorant (h : SmoothPiece M E n (RatioBand.strip a b)) (hn : 4 ≤ n)
    (hab : a ≤ b) (he : working ⊆ RatioBand.strip a b)
    (hc : (∫ x in RatioBand.strip a b, curvatureSum n (W M E) x) ≤ B)
    (hε : 2*(slabCost 1*B) ≤ ε^2) :
    ∃ F, MixedLow F (ε^2) ∧ ∀ᵐ x ∂volume.restrict working,
      Calc.extreme 1 (W M E) x ≤ F (x 1) (x 0) := by
  obtain ⟨F,hF,hf⟩ := h.extreme_mixed hab (k:=1) hn hc
  exact ⟨F,⟨hF.measurable,hF.nonneg,sq_nonneg _,
    hF.slices.mono fun _ hv => ⟨hv.1,hv.2.trans hε⟩⟩,
    work_ae.mono fun _ hx => hf _ (he hx.1)⟩

theorem shell_budget :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {M : Lorentz} {E : Tetrad} {n : ℕ} {a b B ε : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      (∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y) →
      -1 ≤ a → a ≤ -(1/2) → 1/5 ≤ b → b ≤ 1/3 → 5 ≤ n →
      (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ B^2 →
      Attains (RatioBand.strip a b) (geometrySum n M E) (B^2) →
      K*B^2 ≤ ε^2 → ε^2 ≤ 1 → ShellData M E ε := by
  obtain ⟨C,hC,h⟩ := weighted_recovery 1
  let K := max 1 (max (2 * slabCost 1) (max (geometryCost 1) (max (geometryCost 2) (2*C))))
  have hK : 1 ≤ K := le_max_left ..
  have hm : 2 * slabCost 1 ≤ K := le_max_of_le_right (le_max_left ..)
  have hg : geometryCost 1 ≤ K :=
    le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have hd : geometryCost 2 ≤ K :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
  have hl : 2*C ≤ K :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))
  refine ⟨K,hK,?_⟩
  intro M E n a b B ε hs hr ha hu ht hb hn hc ha' hk he
  have hab : a < b := by linarith only [hu,ht]
  have hf := includes_work (by linarith only [hu]) ht
  have hp {D : ℝ} (hD : D ≤ K) :=
    (mul_le_mul_of_nonneg_right hD (sq_nonneg B)).trans hk
  refine ⟨?_,bulk_low hs (by omega) ha hb hf
    (hc.trans (by simpa using hp hK)),low_majorant hs (by omega) hab.le hf hc
      (by simpa only [mul_assoc] using hp hm)⟩
  intro x hx h₀
  refine ⟨(geometry_sobolev hr ha' hab (by omega) (hf hx) h₀ (k:=1)).trans (hp hg),?_⟩
  have hh := h hs hr ha hu (by linarith only [ht]) hb hn (sq_nonneg _) (sq_nonneg _)
    hc ha' ((hp hd).trans he) _ (hf hx) h₀
  exact hh.trans (by linarith only [hp hl])

theorem budget_tail :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {M : ℕ → Lorentz} {E : ℕ → Tetrad} {n k : ℕ} {a b B ε : ℝ},
      AnnularTail M E a b B n k → 1/5 ≤ b → K*B^2 ≤ ε^2 → ε^2 ≤ 1 →
        ∀ᶠ j in atTop, ShellData (M j) (E j) ε := by
  obtain ⟨K,hK,h⟩ := shell_budget
  refine ⟨K,hK,?_⟩
  intro M E n k a b B ε ha hb hk he
  filter_upwards [ha.high] with j hj
  obtain ⟨hs,hv,hf,hc,hg⟩ := hj
  exact h hs (hs.annular_chart hv hf) ha.left ha.lower hb ha.right
    (by have := ha.order; omega) hc hg hk he

end Vacuum.Cap
