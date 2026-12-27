module

public import Vacuum.Geometry.LineCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The moving signed interface does not require a bound on a
restricted curvature jet. The initial value of the corrected
transport quantity comes from the bulk itself by rescaling at
the fixed negative ratio. Reinstating the correction uses only
the actual angular connection and the weighted incoming shear.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter

variable {a b A B : ℝ} {n k : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec}

theorem sumSq_sub {f g : Scalar} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    sumSq n (fun y => f y - g y) x ≤ 2 * sumSq n f x + 2 * sumSq n g x := by
  have hh := sumSq_add hf (contDiffAt_const.mul hg (f:=fun _ => (-1:ℂ)))
  rw [sumSq_const (-1) hg] at hh
  simpa only [neg_one_mul,Complex.normSq_neg,Complex.normSq_one,one_mul,sub_eq_add_neg] using hh

theorem correction_point (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {A : ℝ},
      ClassicalAt M E k x → x ∈ RatioBand.full →
      geometrySum k M E x ≤ A → A ≤ 1 →
      weightedSum k (1/3) (correction M E) x ≤ C * A^2 := by
  have hc := CoeffBound.regular_part (entry_geometry k .Cbar (by norm_num [Entry.exponent]))
  have hb := CoeffBound.shape_part (shear_control k)
  obtain ⟨C,hC,he⟩ := (hc.multiply hb).estimate (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨C,hC,?_⟩
  intro M E x A h hx hg ha
  let s : Site k := ⟨M,E,x,h,(geometrySum_mono (low_le _) _ _ _).trans (hg.trans ha)⟩
  apply (mul_le_mul_of_nonneg_left (he s hx) (mag_nonneg (1/3) s.x)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Site.shapeRate,mul_left_comm,← mul_assoc (mag (1/3) s.x),← mag_add s.annular,
    add_neg_cancel,mag_zero,one_mul,← sq]
  exact pow_le_pow_left₀ (s.geom_nonneg _) hg 2

theorem SmoothPiece.initial_light (h : SmoothPiece M E n (RatioBand.strip a b))
    (ha : a ≤ -(1/2)) (hb : 0 ≤ b) (hk : k+4 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A)
    (hx : x ∈ RatioBand.strip a b) (i : Slot) :
    sumSq k (fun y => W M E y i.succ) (entryPoint a x) ≤ 2*(fullCost k 0 * A) := by
  have ha' : a < 0 := by linarith
  have hp : entryPoint a x ∈ RatioBand.strip a b := entryPoint_mem hx
  obtain ⟨hv,hs,h₂,h₃⟩ := strip_iff.mp hp
  have hu : entryPoint a x 0 / entryPoint a x 1 ≠ 0 := by
    rw [entryPoint_ratio hx]
    exact ha'.ne
  have hh := dyadic_estimate ha'.le hb hs hu hv (square_point h₂ h₃)
    (h.slot_smooth i.succ) (lowPower_nonneg i.succ) hk (h.low_slot i.succ he)
  change |entryPoint a x 0 / entryPoint a x 1|^(lowPower i.succ + 1) *
    sumSq _ _ (Round.travel _ (angles (entryPoint a x)) _) ≤ _ at hh
  rw [travel_self hv,entryPoint_ratio hx,abs_of_neg ha'] at hh
  simp only [lowPower,Fin.succ_ne_zero,↓reduceIte,zero_add,Real.rpow_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha
    (sumSq_nonneg k (fun y => W M E y i.succ) (entryPoint a x))]

theorem entry_weight (ha : a ≤ -(1/2)) (hx : x ∈ RatioBand.strip a b) :
    1/2 ≤ mag (1/3) (entryPoint a x) := by
  rw [mag,entryPoint_ratio hx,abs_of_neg (show a < 0 by linarith)]
  apply le_trans (b:=(1/2:ℝ)^(1/3:ℝ))
  · exact Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)

theorem SmoothPiece.corrected_entry (h : SmoothPiece M E n (RatioBand.strip a b))
    (ha : a ≤ -(1/2)) (hb : 0 ≤ b) (hk : k+4 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A)
    (hx : x ∈ RatioBand.strip a b)
    (hp : weightedSum k (1/3) (correction M E) (entryPoint a x) ≤ B)
    (i : Slot) :
    sumSq k (second M E i) (entryPoint a x) ≤ 4*(fullCost k 0 * A + B) := by
  have hr := (h.reserve (entryPoint_mem hx)).weaken (show k ≤ n by omega)
  have hh := h.initial_light ha hb hk he hx i
  have hu := (mul_le_mul_of_nonneg_right (entry_weight ha hx)
    (sumSq_nonneg k (correction M E) (entryPoint a x))).trans hp
  change sumSq k (fun y => W M E y i.succ - if i = 1 then correction M E y else 0) _ ≤ _
  by_cases hi : i = 1
  · simp only [hi,↓reduceIte] at hh ⊢
    apply (sumSq_sub ((contDiffAt_pi.mp hr.W_reg (Fin.succ 1)).of_le (Nat.cast_le.mpr
      (Nat.le_succ k))) (hr.P_reg.of_le (Nat.cast_le.mpr (Nat.le_succ _)))).trans
    linarith only [hh,hu]
  simp only [hi,↓reduceIte,sub_zero]
  linarith only [hh,hu,sumSq_nonneg k (correction M E) (entryPoint a x),
    sumSq_nonneg k (fun y => W M E y i.succ) (entryPoint a x)]

end Vacuum.Geometry.Spin.Spherical.Calc
