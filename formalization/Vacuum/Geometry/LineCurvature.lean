module

public import Vacuum.Geometry.LineTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Conversion of curvature volume into light-slot flux on each fixed
incoming segment. Corrected second-slot propagation stays linear
in the high curvature volume and quadratic in the high geometric
square norm. There is no differentiated initial restriction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter

variable {a b A B : ℝ} {n k : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec}

theorem SmoothPiece.light_line (h : SmoothPiece M E n (RatioBand.strip a b))
    (hab : a ≤ b) (hk : k+3 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A)
    (hx : x ∈ RatioBand.strip a b) :
    IntegrableOn (lighter k (W M E) ∘ incomingLine x) (segment a b x) ∧
    (∫ t in segment a b x, lighter k (W M E) (incomingLine x t)) ≤ 8*(slabCost k*A) := by
  have hp (i : Slot) : (∫ y in RatioBand.strip a b,
      sumSq n (fun z => W M E z i.succ) y) ≤ A := by
    simpa only [weightedSum,lowPower,Fin.succ_ne_zero,↓reduceIte,mag_zero,one_mul]
      using h.low_slot i.succ he
  have ht (i : Slot) := integral_line (h.slot_smooth i.succ) hab hk (hp i) hx
  have hu (i : Slot) (_ : i ∈ Finset.univ) :
      Integrable (fun t => sumSq k (fun z => W M E z i.succ) (incomingLine x t))
        (volume.restrict (segment a b x)) := (ht i).1
  refine ⟨integrable_finsetSum _ hu,?_⟩
  unfold lighter
  rw [integral_finsetSum _ hu]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ht i).2)).trans_eq
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem RatioBand.line_width (ha : -1 ≤ a) (hb : b ≤ 1/3) (hx : x ∈ RatioBand.strip a b) :
    volume.real (segment a b x) ≤ 4 := by
  obtain ⟨hv,_,_,_⟩ := strip_iff.mp hx
  rw [segment,Real.volume_real_Icc]
  apply max_le _ (by norm_num)
  have hp := (show (0:ℝ) ≤ 1 by norm_num).trans hv.1
  linarith only [mul_le_mul_of_nonneg_right ha hp,mul_le_mul_of_nonneg_right hb hp,hv.2]

theorem SmoothPiece.transport_line (h : SmoothPiece M E n (RatioBand.strip a b))
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) (hk : k+4 ≤ n)
    (he : (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A)
    (hx : x ∈ RatioBand.strip a b) {i : Slot} {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 →
      weightedSum k (5/6) (normal (second M E i)) y ≤ C*(lighter (k+1) (W M E) y + B^2)) :
    sumSq k (second M E i) x ≤ 2 * sumSq k (second M E i) (entryPoint a x) +
      crossRate k * (C*(8*(slabCost (k+1)*A) + 4*B^2)) := by
  obtain ⟨hi,hu⟩ := h.light_line (k:=k+1) hab hk he hx
  have hd := h.second_domain (k:=k) (by omega) i
  have hc : IntegrableOn (fun _ => B^2) (segment a b x) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply hd.line_transport hx
  apply (setIntegral_mono_ae_restrict (hd.line_input hx) ((hi.fun_add hc).const_mul C) ?_).trans
  · rw [integral_const_mul,integral_add hi hc,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hu
      (mul_le_mul_of_nonneg_right (line_width ha hb hx) (sq_nonneg _))) hC
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem (show MeasurableSet (segment a b x) from measurableSet_Icc),
    ae_restrict_of_ae hz] with t ht' hn
  exact ht _ (segment_maps hx ht') (by simpa)

end Vacuum.Geometry.Spin.Spherical.Calc
