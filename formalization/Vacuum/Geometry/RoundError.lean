module

public import Vacuum.Geometry.ChartDensity
public import Vacuum.Geometry.RoundCollar
public import Vacuum.Geometry.WedgeGauss
import Mathlib.Tactic.Ring

/-!
Cancellation of the angular partition derivative. The transition
hypothesis is only needed on the mutual compact collar. The proof
uses the Jacobian of the genuine spacetime chart, with physical
density on each side, and does not assume integrability off the strip.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set MeasureTheory

def leakage (X : Vec → Vec) (x : Vec) := D (X x) partition x

variable {M N : Lorentz} {X Y : Vec → Vec} {a b : Vec} {r : Wedge}

theorem leakage_support (h : r.strip a b ⊆ M.domain) (X : Vec → Vec) :
    (∫ x, leakage X x ∂M.volumeOn (r.strip a b)) =
      ∫ x in r.strip a b ∩ collar, M.volumeDensity x * leakage X x := by
  have hh : collar.indicator (fun x => M.volumeDensity x * leakage X x) =
      fun x => M.volumeDensity x * leakage X x := by
    funext x
    by_cases hx : x ∈ collar
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,leakage,partition_flat hx,mul_zero]
  rw [M.physical_integral (r.strip_compact a b).measurableSet h,
    ← setIntegral_indicator collar_closed.measurableSet,hh]

theorem leakage_cancel (hab : AngularBox a b)
    (hm : r.strip a b ⊆ M.domain) (hn : r.strip a b ⊆ N.domain)
    (hg : ∀ x ∈ r.strip a b ∩ collar, M.IsometryAt N changeChart x)
    (ht : ∀ x ∈ r.strip a b ∩ collar, Y (changeChart x) = D (X x) changeChart x) :
    (∫ x, leakage X x ∂M.volumeOn (r.strip a b)) +
      (∫ x, leakage Y x ∂N.volumeOn (r.strip a b)) = 0 := by
  have hs := (r.strip_compact a b).measurableSet.inter collar_closed.measurableSet
  have hd : ∀ x ∈ r.strip a b ∩ collar, HasFDerivWithinAt changeChart
      (fderiv ℝ changeChart x) (r.strip a b ∩ collar) x :=
    fun x hx => (hg x hx).diff.hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd (change_inj r a b)
    (fun x => N.volumeDensity x * leakage Y x)
  rw [hab.image_strip] at he
  rw [leakage_support hm,leakage_support hn,he,add_comm,← eq_neg_iff_add_eq_zero,
    ← integral_neg]
  apply setIntegral_congr_fun hs
  intro x hx
  have hk := eq_neg_of_add_eq_zero_left (partition_derivative (collar_point hx.2) (X x))
  dsimp only
  rw [(hg x hx).volume_change,smul_eq_mul,leakage,leakage,ht x hx,hk]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
