module

public import Vacuum.Geometry.DoubledIntegral
import Mathlib.Tactic.FunProp

/-! Regularity of the weighted physical current up to both sides
of u=0. The normal derivative only has to exist off the front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b q : ℝ} {n : ℕ}
  {C : Cutoff} {x : Vec} {X : Vec → Vec} {S : Set Vec}

theorem scaled_cont (q : ℝ) (hx : ContinuousOn X S) :
    ContinuousOn (scaledCurrent q X) S :=
  (slopeWeight_diff q).continuous.continuousOn.smul hx

theorem scaled_diff (q : ℝ) (hx : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (scaledCurrent q X) x :=
  (slopeWeight_diff q x).smul hx

theorem scaled_integrable (h : SmoothPiece M E n S) (C : Cutoff) (q : ℝ) :
    Integrable (M.divergence (scaledCurrent q (hierarchy n C M E))) (M.volumeOn S) := by
  have hc := (slopeWeight_diff q).continuous
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuousOn hc.continuousOn
  have hi := (h.hierarchy_integrable C).bdd_mul hc.aestronglyMeasurable
    ((M.volume_mem h.compact.measurableSet).mono hB)
  have hj : Integrable (fun x => hierarchy n C M E x 1) (M.volumeOn S) := by
    apply (M.physical_integrable h.compact.measurableSet h.domain).mpr
    exact ((M.volumeContinuous h.domain).mul
      ((coord 1).continuous.comp_continuousOn (h.hierarchy_cont C))).integrableOn_compact h.compact
  apply (hi.add (hj.const_mul q)).congr
  have hz : ∀ᵐ x ∂M.volumeOn S, x 0 ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (Wedge.away 0 0))
  filter_upwards [M.volume_mem h.compact.measurableSet,hz] with x hx hx'
  exact (weighted_div M q (h.hierarchy_diff C hx hx')).symm

theorem scaled_window (h : SmoothPiece M E n (window a b)) (ha : a ≤ b)
    (hs : b ≤ 0 ∨ 0 ≤ a) (C : Cutoff) (q : ℝ) :
    Wedge.ratio.Regular M (scaledCurrent q (hierarchy n C M E)) (Round.base a) (top b) :=
  ⟨window_range ha,hs,h.domain,scaled_cont q (h.hierarchy_cont C),
    fun _ hx hx' => scaled_diff q (h.hierarchy_diff C hx hx'),scaled_integrable h C q⟩

theorem transfer_scaled (h : Covered M N E F n x) (C : Cutoff) (q : ℝ) :
    scaledCurrent q (hierarchy n C N F) (changeChart x) =
      D (scaledCurrent q (hierarchy n C M E) x) changeChart x := by
  simp only [scaledCurrent,change_v,h.hierarchy_transfer C,D,map_smul]

theorem transfer_div (hw : Window n M N E F a b) (hx : x ∈ window a b ∩ Round.collar)
    (hu : x 0 ≠ 0) (C : Cutoff) (q : ℝ) :
    N.divergence (scaledCurrent q (hierarchy n C N F)) (changeChart x) =
      M.divergence (scaledCurrent q (hierarchy n C M E)) x := by
  have hh := hw.covered hx
  exact hh.overlap.isometry.divergence (scaled_diff q (hw.front.hierarchy_diff C hx.1 hu))
    (scaled_diff q (hw.back.hierarchy_diff C (hw.box.change_strip hx).1 (by rwa [change_u])))
    (hh.germ.mono fun _ hp => transfer_scaled hp C q)

end Vacuum.Geometry.Spin.Spherical.Launch
