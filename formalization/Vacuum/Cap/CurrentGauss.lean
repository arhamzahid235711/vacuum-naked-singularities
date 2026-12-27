module

public import Vacuum.Cap.CurrentRegular
import Mathlib.Tactic.Abel

/-! The annular divergence theorem for a comparison of two
physical solutions, each given on the full sphere in its own atlas.
The first metric determines the physical measure of the comparison. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory

structure Windows (P Q : Face) (a b : ℝ) : Prop where
  positive : 0 < a
  ordered : a ≤ b
  primary : Window 0 P.M Q.M P.E Q.E a b
  secondary : Window 0 P.N Q.N P.F Q.F a b

namespace Windows

variable {P Q : Face} {a b : ℝ} {x : Vec}
variable (h : Windows P Q a b)
include h

theorem overlap (hx : x ∈ window a b ∩ collar) : P.OnOverlap Q x :=
  ⟨h.primary.covered hx,h.secondary.covered hx⟩

theorem north (C : Cutoff) (A : Multiplier) :
    Wedge.ratio.Regular P.M (P.measured C A) (base a) (top b) :=
  Face.wedge_flux h.positive h.ordered h.primary.front h.secondary.front C A

theorem south (C : Cutoff) (A : Multiplier) :
    Wedge.ratio.Regular Q.M (Q.measured C A) (base a) (top b) :=
  Face.wedge_flux h.positive h.ordered h.primary.back h.secondary.back C A

theorem divergence (C : Cutoff) (A : Multiplier)
    (hx : x ∈ window a b ∩ collar) (hn : x 0 ≠ 0) :
    Q.M.divergence (Q.measured C A) (changeChart x) = P.M.divergence (P.measured C A) x := by
  have hh := h.overlap hx
  exact hh.primary.overlap.isometry.divergence ((h.north C A).diff x hx.1 hn)
    ((h.south C A).diff _ (h.primary.box.change_strip hx).1 (by rwa [change_u]))
    (hh.germ.mono fun _ hp => hp.measured_transfer C A)

theorem gauss (C : Cutoff) (A : Multiplier) :
    (∫ x, P.M.divergence (P.measured C A) x ∂portion (P.M.volumeOn (window a b))) +
    (∫ x, Q.M.divergence (Q.measured C A) x ∂portion (Q.M.volumeOn (window a b))) =
      timeNet Wedge.ratio P.M (P.measured C A) (base a) (top b) +
      timeNet Wedge.ratio Q.M (Q.measured C A) (base a) (top b) :=
  round_gauss h.primary.box (h.north C A) (h.south C A)
    (fun _ hx => (h.primary.charts _ hx).isometry) (fun _ hx => (h.overlap hx).measured_transfer C A)

theorem swap {f g : Vec → ℝ}
    (hf : ∀ {x}, x ∉ collar → f x = 0) (hg : ∀ {x}, x ∉ collar → g x = 0)
    (hp : ∀ {x}, x ∈ collar → g (changeChart x) = f x) (C : Cutoff) (A : Multiplier) :
    (∫ x, g x * Q.M.divergence (Q.measured C A) x ∂Q.M.volumeOn (window a b)) =
    (∫ x, f x * P.M.divergence (P.measured C A) x ∂P.M.volumeOn (window a b)) := by
  have hs := (Wedge.ratio.strip_compact (base a) (top b)).measurableSet.inter
    collar_closed.measurableSet
  have hd : ∀ x ∈ window a b ∩ collar, HasFDerivWithinAt changeChart
      (fderiv ℝ changeChart x) (window a b ∩ collar) x :=
    fun x hx => (h.primary.charts x hx).isometry.diff.hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd
    (change_inj Wedge.ratio (base a) (top b))
    (fun x => Q.M.volumeDensity x * (g x * Q.M.divergence (Q.measured C A) x))
  rw [h.primary.box.image_strip] at he
  unfold window
  rw [collapse_weight h.primary.back.compact h.primary.back.domain hg,
    collapse_weight h.primary.front.compact h.primary.front.domain hf,he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (Wedge.away 0 0)] with x hx hn
  rw [(h.primary.charts x hx).isometry.volume_change,smul_eq_mul,h.divergence C A hx hn,hp hx.2]
  ring

theorem blended_gauss (C : Cutoff) (A : Multiplier) :
    (∫ x, P.M.divergence (P.measured C A) x ∂blended (P.M.volumeOn (RatioBand.strip a b))) +
    (∫ x, Q.M.divergence (Q.measured C A) x ∂blended (Q.M.volumeOn (RatioBand.strip a b))) =
      timeNet Wedge.ratio P.M (P.measured C A) (base a) (top b) +
      timeNet Wedge.ratio Q.M (Q.measured C A) (base a) (top b) := by
  have he := h.swap outer_off extra_off (fun hx => other_extra hx) C A
  have hf := h.swap extra_off outer_off
    (fun hx => by rw [extraWeight,indicator_of_mem hx,Function.comp_apply]) C A
  have hn : Integrable (P.M.divergence (P.measured C A)) (P.M.volumeOn (window a b)) :=
    (h.north C A).integrable
  have hs : Integrable (Q.M.divergence (Q.measured C A)) (Q.M.volumeOn (window a b)) :=
    (h.south C A).integrable
  rw [← h.gauss C A,blended_split hn,blended_split hs,he,hf,window_volume,window_volume]
  abel

end Windows

end Vacuum.Cap.Comparison
