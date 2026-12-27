module

public import Vacuum.Geometry.CollarPortion
import Mathlib.Tactic.Ring

/-!
Transfer of localized divergence integrals by the chart isometry.
The transformed integrals use the very same northern and southern
squares as the conormal Sobolev and elliptic estimates.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Filter MeasureTheory Set Calc Shell

variable {M N : Lorentz} {X Y : Vec → ℝ} {S : Set Vec}
    {E F : Tetrad} {r : Wedge} {a b : Vec} {n : ℕ}

theorem portion_split {μ : Measure Vec} (hi : Integrable X μ) :
    (∫ x, X x ∂portion μ) = (∫ x, X x ∂portion (μ.restrict unitSquare)) +
      (∫ x, outerWeight x * X x ∂μ) := by
  rw [portion_integral,portion_integral,
    ← integral_add_compl unitSquare_measurable (portion_integrable hi)]
  apply congrArg (_ + ·)
  rw [← integral_indicator unitSquare_measurable.compl]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ unitSquareᶜ <;> simp only [outerWeight,indicator,hx,↓reduceIte,zero_mul]

theorem extra_split (μ : Measure Vec) (X : Vec → ℝ) :
    (∫ x, X x ∂extra (μ.restrict unitSquare)) = ∫ x, extraWeight x * X x ∂μ := by
  rw [extra_integral,← integral_indicator unitSquare_measurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ unitSquare
    · rw [indicator_of_mem hx]
    simp only [indicator_of_notMem hx,extra_outside hx,zero_mul]

theorem collapse_weight (hs : IsCompact S) (hm : S ⊆ M.domain)
    {f : Vec → ℝ} (hf : ∀ {x}, x ∉ collar → f x = 0) (X : Vec → ℝ) :
    (∫ x, f x * X x ∂M.volumeOn S) =
      ∫ x in S ∩ collar, M.volumeDensity x * (f x * X x) := by
  rw [M.physical_integral hs.measurableSet hm,← setIntegral_indicator collar_closed.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ collar
    · rw [indicator_of_mem hx]
    simp only [indicator_of_notMem hx,hf hx,zero_mul,mul_zero]

theorem AngularPiece.swap (h : AngularPiece n M N E F r a b) {f g : Vec → ℝ}
    (hf : ∀ {x}, x ∉ collar → f x = 0) (hg : ∀ {x}, x ∉ collar → g x = 0)
    (hp : ∀ {x}, x ∈ collar → g (changeChart x) = f x) (C : Cutoff) :
    (∫ x, g x * N.divergence (hierarchy n C N F) x ∂N.volumeOn (r.strip a b)) =
    (∫ x, f x * M.divergence (hierarchy n C M E) x ∂M.volumeOn (r.strip a b)) := by
  have hs := (r.strip_compact a b).measurableSet.inter collar_closed.measurableSet
  have hd : ∀ x ∈ r.strip a b ∩ collar, HasFDerivWithinAt changeChart
      (fderiv ℝ changeChart x) (r.strip a b ∩ collar) x :=
    fun x hx => (h.charts x hx).isometry.diff.hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd (change_inj r a b)
    (fun x => N.volumeDensity x * (g x * N.divergence (hierarchy n C N F) x))
  rw [h.box.image_strip] at he
  rw [collapse_weight h.back.compact h.back.domain hg,
    collapse_weight h.front.compact h.front.domain hf,he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (Wedge.away 0 0)] with x hx hn
  rw [(h.charts x hx).isometry.volume_change,smul_eq_mul,h.divergence C hx hn,hp hx.2]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
