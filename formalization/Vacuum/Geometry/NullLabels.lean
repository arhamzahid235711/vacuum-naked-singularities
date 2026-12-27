module

public import Vacuum.Geometry.FrontPayment
public import Vacuum.Geometry.HierarchyCausal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! The incoming face in fixed ratio and angular labels. The
physical flux is nonnegative, including at the moving front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {a b t : ℝ} {n : ℕ}
  {x : Vec} {p : RayLabels}

def clockDomain (a b : ℝ) : Set RayLabels := Icc a b ×ˢ square 2

def atClock (t : ℝ) (p : RayLabels) := place (p.1*t) t p.2

def clockValue (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (t : ℝ) (p : RayLabels) :=
  t * faceValue n C M E (coord 1) (atClock t p)

def clockFlux (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t : ℝ) :=
  ∫ p in clockDomain a b, clockValue n C M E t p

def signedFlux (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a : ℝ) :=
  ∫ w in wide, faceValue n C M E (sloped a) (atRatio a w)

theorem clock_compact (a b : ℝ) : IsCompact (clockDomain a b) :=
  isCompact_Icc.prod isCompact_Icc

theorem clock_domain (a b : ℝ) :
    faceDomain a b 1 = ratioEquiv ⁻¹' clockDomain a b := by
  ext y
  constructor
  · intro h
    refine ⟨⟨h.1 0,h.2 0⟩,?_,?_⟩
    · intro i; fin_cases i
      · exact h.1 1
      · exact h.1 2
    · intro i; fin_cases i
      · exact h.2 1
      · exact h.2 2
  intro h
  constructor <;> intro i <;> fin_cases i
  · exact h.1.1
  · exact h.2.1 0
  · exact h.2.1 1
  · exact h.1.2
  · exact h.2.2 0
  · exact h.2.2 1

theorem face_clock_point (t : ℝ) (y : FacePoint) :
    facePoint 1 t y = atClock t (ratioEquiv y) := by
  funext i
  fin_cases i
  · change liftFace 1 t y 0 * Wedge.ratio.width (liftFace 1 t y) = _
    rw [RatioBand.width]
    rfl
  · rfl
  · rfl
  · rfl

theorem clock_face (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t : ℝ) :
    Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base a) (top b) 1 t =
      clockFlux n C M E a b t := by
  rw [face_null,faceIntegral,clock_domain,← integral_const_mul]
  simp only [face_clock_point]
  have hp : MeasurePreserving ratioEquiv volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  exact (hp.restrict_preimage (clock_compact a b).measurableSet).integral_comp'
    (clockValue n C M E t)

theorem clock_zero (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a t : ℝ) :
    clockFlux n C M E a a t = 0 := by
  have he : volume (clockDomain a a) = 0 := by
    rw [clockDomain,Measure.volume_eq_prod ℝ Point,Measure.prod_prod,Icc_self,
      measure_singleton,zero_mul]
  rw [clockFlux,Measure.restrict_eq_zero.mpr he,integral_zero_measure]

theorem clock_at (ht : t ∈ doubled) (hp : p ∈ clockDomain a b) :
    atClock t p ∈ window a b :=
  window_iff.mpr ⟨ht,show p.1*t/t ∈ Icc a b from
    (mul_div_cancel_right₀ _ (zero_lt_one.trans_le ht.1).ne') ▸ hp.1,
    ⟨hp.2.1 0,hp.2.2 0⟩,⟨hp.2.1 1,hp.2.2 1⟩⟩

theorem clock_cont (h : SmoothPiece M E n (window a b)) (ht : t ∈ doubled) (C : Cutoff) :
    ContinuousOn (clockValue n C M E t) (clockDomain a b) := by
  have hc : Continuous (atClock t) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [atClock,place] <;> fun_prop
  have hm := M.volumeContinuous h.domain
  have hf := (coord 1).continuous.comp_continuousOn
    (partition_continuous.continuousOn.smul (h.hierarchy_cont C))
  exact ((hm.mul hf).comp hc.continuousOn (fun _ hy => clock_at ht hy)).const_mul _

theorem clock_positive (h : SmoothPiece M E n (window a b)) (ht : t ∈ doubled)
    (C : Cutoff) (hp : p ∈ clockDomain a b) : 0 ≤ clockValue n C M E t p := by
  have hy := h.chart _ (clock_at ht hp)
  obtain ⟨h₁,h₂,h₃⟩ := hy.v_coordinates
  have he := hierarchy_lower hy C n (coord 1) 0
  simp only [coord_apply,hy.incoming,axis_apply,h₁,h₂,h₃] at he
  have hh : 0 ≤ hierarchy n C M E (atClock t p) 1 := by simpa using he
  rw [clockValue,faceValue,coord_apply,localize,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (zero_le_one.trans ht.1) (mul_nonneg (M.volume_pos hy.here.inside).le
    (mul_nonneg (partition_range _).1 hh))

theorem clock_nonneg (h : SmoothPiece M E n (window a b)) (ht : t ∈ doubled)
    (C : Cutoff) : 0 ≤ clockFlux n C M E a b t :=
  setIntegral_nonneg (clock_compact ..).measurableSet (fun _ hy => clock_positive h ht C hy)

end Vacuum.Geometry.Spin.Spherical.Launch
