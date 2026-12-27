module

public import Vacuum.Geometry.GaugeSobolev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Fubini at fixed signed ratio, including the factor v from the
Jacobian. Working on regular compact strips gives actual measurable
representatives without choosing values on exceptional radial lines.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Set Filter Calc

theorem compact_integral {α β : Type*} [MetricSpace α] [MetricSpace β]
    [MeasureSpace β] [BorelSpace β] [IsFiniteMeasureOnCompacts (volume : Measure β)]
    {S : Set α} {T : Set β} {F : α → β → ℝ} (hs : IsCompact S) (ht : IsCompact T)
    (hf : ContinuousOn (Function.uncurry F) (S ×ˢ T)) :
    ContinuousOn (fun x => ∫ y in T, F x y) S := by
  obtain ⟨C,hC⟩ := (hs.prod ht).exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (bound:=fun _ => C)
  · intro x hx
    exact (hf.comp (f:=fun y => (x,y)) (by fun_prop) (fun _ hy => ⟨hx,hy⟩)).aestronglyMeasurable
      ht.measurableSet
  · intro x hx
    exact (ae_restrict_mem ht.measurableSet).mono fun y hy => hC (x,y) ⟨hx,hy⟩
  · exact integrableOn_const ht.measure_lt_top.ne
  exact (ae_restrict_mem ht.measurableSet).mono fun y hy =>
    hf.comp (f:=fun x => (x,y)) (by fun_prop) (fun _ hx => ⟨hx,hy⟩)

def ratioDensity (F : Vec → ℝ) (s v : ℝ) := v * slice (s*v) v F

def ratioMass (F : Vec → ℝ) (s : ℝ) := ∫ v in doubled, ratioDensity F s v

variable {a b s v : ℝ} {F : Vec → ℝ}

theorem travel_mem (hs : s ∈ Icc a b) (hv : v ∈ doubled) {z : Point} (hz : z ∈ disk) :
    travel s z v ∈ RatioBand.strip a b :=
  RatioBand.tile hv (show s*v/v ∈ Icc a b by
    rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv.1).ne']; exact hs) z hz

theorem ratioDensity_cont (hf : ContinuousOn F (RatioBand.strip a b)) :
    ContinuousOn (Function.uncurry (ratioDensity F)) (Icc a b ×ˢ doubled) := by
  have hh : Continuous (fun p : (ℝ × ℝ) × Point => travel p.1.1 p.2 p.1.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [travel,place] <;> fun_prop
  have hc := hf.comp hh.continuousOn
    (show MapsTo _ ((Icc a b ×ˢ doubled) ×ˢ disk) (RatioBand.strip a b) from
      fun _ hp => travel_mem hp.1.1 hp.1.2 hp.2)
  exact continuous_snd.continuousOn.mul (compact_integral
    (F:=fun (p : BasePlane) z => F (travel p.1 z p.2)) (isCompact_Icc.prod isCompact_Icc) isCompact_Icc hc)

theorem ratioMass_cont (hf : ContinuousOn F (RatioBand.strip a b)) :
    ContinuousOn (ratioMass F) (Icc a b) :=
  compact_integral isCompact_Icc isCompact_Icc (ratioDensity_cont hf)

theorem ratioMass_nonneg (hf : ∀ x ∈ RatioBand.strip a b, 0 ≤ F x)
    (hs : s ∈ Icc a b) : 0 ≤ ratioMass F s := by
  apply setIntegral_nonneg measurableSet_Icc
  intro v hv
  exact mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hv.1)
    (setIntegral_nonneg disk_measurable (fun _ hz => hf _ (travel_mem hs hv hz)))

theorem ratio_box (a b : ℝ) :
    Icc (RatioBand.start a) (RatioBand.stop b) = tile (Icc a b ×ˢ doubled) := by
  ext x
  rw [tile_iff]
  constructor
  · exact fun h => ⟨⟨⟨h.1 0,h.2 0⟩,⟨h.1 1,h.2 1⟩⟩,square_point ⟨h.1 2,h.2 2⟩ ⟨h.1 3,h.2 3⟩⟩
  intro h
  constructor <;> intro i <;> fin_cases i
  · exact h.1.1.1
  · exact h.1.2.1
  · exact h.2.1 0
  · exact h.2.1 1
  · exact h.1.1.2
  · exact h.1.2.2
  · exact h.2.2 0
  · exact h.2.2 1

theorem ratioMass_eq (h : a ≤ b) (hi : IntegrableOn F (RatioBand.strip a b)) :
    (∫ s in Icc a b, ratioMass F s) = ∫ x in RatioBand.strip a b, F x := by
  have hh := ((RatioBand.range h).integrable F).mp hi
  rw [RatioBand.strip,(RatioBand.range h).integral,ratio_box]
  rw [ratio_box] at hh
  obtain ⟨hI,he⟩ := tile_integral (measurableSet_Icc.prod measurableSet_Icc) hh
  rw [Measure.volume_eq_prod] at hI he
  rw [he,setIntegral_prod _ hI]
  have hs (s v : ℝ) : slice s v (fun y => Wedge.ratio.width y * F (Wedge.ratio.map y)) =
      ratioDensity F s v := by
    unfold ratioDensity slice
    simp only [Wedge.map,RatioBand.width,place,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [integral_const_mul]
    rfl
  simp_rw [hs]
  rfl

end Vacuum.Geometry.Spin.Spherical.Round
