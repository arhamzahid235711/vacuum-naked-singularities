module

public import Vacuum.Geometry.JetVelocity
public import Vacuum.Geometry.AnnularCurrent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From uniform ordinary launch estimates to the weighted volume and
mixed supremum on a complete outgoing strip. No pointwise control of
the singular weight at u=0 is used. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M : Lorentz} {E : Tetrad} {S : Set Vec} {m n : ℕ}
  {a b A B e : ℝ} {F : Vec → ℝ} {x : Vec}

theorem projected (hx : x ∈ RatioBand.full) : (separate x).2 ∈ chartLabels := by
  obtain ⟨hv,_,h₂,h₃⟩ := RatioBand.strip_iff.mp hx
  refine ⟨hv,?_,?_⟩
  all_goals
    intro i
    fin_cases i
  · exact h₂.1
  · exact h₃.1
  · exact h₂.2
  exact h₃.2

theorem off_ae (S : Set Vec) (hs : MeasurableSet S) :
    ∀ᵐ x ∂volume.restrict S, x ∈ S ∧ x 0 ≠ 0 := by
  have he : ∀ᵐ x : Vec, x 0 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  exact (ae_restrict_mem hs).and (ae_restrict_of_ae he)

theorem attained_const (hs : S ⊆ RatioBand.full) (hm : MeasurableSet S)
    (ha : 0 ≤ A) (hf : ∀ x ∈ S, x 0 ≠ 0 → F x ≤ A) :
    Attains S F (A * volume.real chartLabels) := by
  let P : RayLabels → ℝ := chartLabels.indicator (fun _ => A)
  have hi : Integrable P volume :=
    (integrable_indicator_iff labels_compact.measurableSet).mpr
      (integrableOn_const labels_compact.measure_lt_top.ne)
  have hj : ∫ w, P w = A * volume.real chartLabels := by
    unfold P
    rw [integral_indicator labels_compact.measurableSet,setIntegral_const,smul_eq_mul,mul_comm]
  rw [← hj]
  have hn : ∀ w, 0 ≤ P w := indicator_nonneg (fun _ _ => ha)
  refine ⟨_,MixedHigh.label (measurable_const.indicator labels_compact.measurableSet) hn hi,?_⟩
  filter_upwards [off_ae S hm] with x hx
  exact (hf x hx.1 hx.2).trans_eq (indicator_of_mem (projected (hs hx.1)) (fun _ => A)).symm

theorem volume_const (hs : S ⊆ RatioBand.full) (hc : IsCompact S) (ha : 0 ≤ A)
    (hi : IntegrableOn F S) (hf : ∀ x ∈ S, x 0 ≠ 0 → F x ≤ A) :
    (∫ x in S, F x) ≤ A * volume.real RatioBand.full := by
  have hh : IntegrableOn (fun _ => A) RatioBand.full :=
    integrableOn_const (RatioBand.compact _ _).measure_lt_top.ne
  apply (integral_mono_ae hi (hh.mono_set hs)
    ((off_ae S hc.measurableSet).mono fun x hx => hf x hx.1 hx.2)).trans
  apply (integral_mono_measure (Measure.restrict_mono_set _ hs) (Eventually.of_forall fun _ => ha)
    hh).trans
  rw [setIntegral_const,smul_eq_mul,mul_comm]

def unitWeight := ∫ x in RatioBand.full, mag (-(1/2)) x

theorem unitWeight_nonneg : 0 ≤ unitWeight :=
  integral_nonneg (fun _ => mag_nonneg ..)

theorem volume_singular (hs : S ⊆ RatioBand.full) (hc : IsCompact S) (ha : 0 ≤ A)
    (hi : IntegrableOn F S) (hf : ∀ x ∈ S, x 0 ≠ 0 → F x ≤ mag (-(1/2)) x * A) :
    (∫ x in S, F x) ≤ unitWeight * A := by
  have hh : IntegrableOn (fun x => mag (-(1/2)) x * A) RatioBand.full :=
    (compact_mag (RatioBand.compact _ _) RatioBand.included (by norm_num)).mul_const _
  apply (integral_mono_ae hi (hh.mono_set hs)
    ((off_ae S hc.measurableSet).mono fun x hx => hf x hx.1 hx.2)).trans
  apply (integral_mono_measure (Measure.restrict_mono_set _ hs)
    (Eventually.of_forall fun _ => mul_nonneg (mag_nonneg ..) ha) hh).trans
  rw [integral_mul_const]
  exact le_rfl

def squareSum (m : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  ∑ i : Fin 5, sumSq m (fun y => W M E y i) x

theorem curvature_upper (hx : Annular x) :
    curvatureSum m (W M E) x ≤ mag (-(1/2)) x * squareSum m M E x := by
  rw [← curvature_total,squareSum,Finset.mul_sum]
  apply Finset.sum_le_sum
  exact fun i _ => mul_le_mul_of_nonneg_right ((curvature_allowed hx.band).upper _) (sumSq_nonneg ..)

theorem square_price (hm : m+2 ≤ n) :
    Priced (Trial.base n) (fun p => squareSum m p.M p.E p.x) := by
  unfold squareSum
  apply Priced.sum
  exact fun i _ => Trial.curvature_price hm i

end Vacuum.Geometry.Spin.Spherical.Launch
