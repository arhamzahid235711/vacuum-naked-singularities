module

public import Vacuum.Geometry.DoubledRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gauss theorem for the common v-weight. Both the angular
partition error and the volume changes on the second square cancel. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b : ℝ} {n : ℕ}

def weightedVolume (n : ℕ) (C : Cutoff) (q a b : ℝ) (M : Lorentz) (E : Tetrad) :=
  ∫ x, M.divergence (scaledCurrent q (hierarchy n C M E)) x ∂blended (M.volumeOn (RatioBand.strip a b))

theorem weighted_swap (h : Window n M N E F a b) {f g : Vec → ℝ}
    (hf : ∀ {x}, x ∉ Round.collar → f x = 0) (hg : ∀ {x}, x ∉ Round.collar → g x = 0)
    (hp : ∀ {x}, x ∈ Round.collar → g (changeChart x) = f x) (C : Cutoff) (q : ℝ) :
    (∫ x, g x * N.divergence (scaledCurrent q (hierarchy n C N F)) x ∂N.volumeOn (window a b)) =
    (∫ x, f x * M.divergence (scaledCurrent q (hierarchy n C M E)) x ∂M.volumeOn (window a b)) := by
  have hs := h.front.compact.measurableSet.inter collar_closed.measurableSet
  have hd : ∀ x ∈ window a b ∩ Round.collar, HasFDerivWithinAt changeChart
      (fderiv ℝ changeChart x) (window a b ∩ Round.collar) x :=
    fun x hx => (h.charts x hx).isometry.diff.hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd
    (change_inj Wedge.ratio (Round.base a) (top b))
    (fun x => N.volumeDensity x * (g x * N.divergence (scaledCurrent q (hierarchy n C N F)) x))
  rw [h.box.image_strip] at he
  unfold window
  rw [collapse_weight h.back.compact h.back.domain hg,
    collapse_weight h.front.compact h.front.domain hf,he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (Wedge.away 0 0)] with x hx hn
  rw [(h.charts x hx).isometry.volume_change,smul_eq_mul,transfer_div h hx hn C q,hp hx.2]
  ring

theorem weighted_gauss (h : Window n M N E F a b) (hab : a ≤ b)
    (hs : b ≤ 0 ∨ 0 ≤ a) (C : Cutoff) (q : ℝ) :
    weightedVolume n C q a b M E + weightedVolume n C q a b N F =
      timeNet Wedge.ratio M (scaledCurrent q (hierarchy n C M E)) (Round.base a) (top b) +
      timeNet Wedge.ratio N (scaledCurrent q (hierarchy n C N F)) (Round.base a) (top b) := by
  have he := weighted_swap h outer_off extra_off (fun hx => other_extra hx) C q
  have hf := weighted_swap h extra_off outer_off
    (fun hx => by rw [extraWeight,indicator_of_mem hx,Function.comp_apply]) C q
  have hg := round_gauss h.box (scaled_window h.front hab hs C q)
    (scaled_window h.back hab hs C q) (fun _ hx => (h.charts _ hx).isometry)
    (fun _ hx => transfer_scaled (h.covered hx) C q)
  unfold weightedVolume
  rw [← window_volume,← window_volume N,← hg]
  unfold window at he hf ⊢
  rw [blended_split (scaled_integrable h.front C q),blended_split (scaled_integrable h.back C q),
    he,hf]
  abel

theorem weighted_add (h : SmoothPiece M E n (RatioBand.strip a b))
    (ha : a ≤ 0) (hb : 0 ≤ b) (C : Cutoff) (q : ℝ) :
    weightedVolume n C q a b M E =
      weightedVolume n C q a 0 M E + weightedVolume n C q 0 b M E := by
  have hi := (scaled_integrable h C q).mono_measure (blended_le _)
  rw [blended_volume ha hb] at hi
  rw [weightedVolume,blended_volume ha hb,integral_add_measure
    (hi.mono_measure (Measure.le_add_right le_rfl))
    (hi.mono_measure (Measure.le_add_left le_rfl))]
  rfl

end Vacuum.Geometry.Spin.Spherical.Launch
