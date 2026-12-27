module

public import Vacuum.Geometry.RatioLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise propagation along a complete incoming line including both
traces on the moving interface. The normal integrand uses exponent
5/6 in its squared weight. Angular indices are unrestricted.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set RatioBand Round Filter

variable {a b A : ℝ} {n k : ℕ} {f : Scalar} {x : Vec} {M : Lorentz} {E : Tetrad}

def entryPoint (a : ℝ) (x : Vec) := incomingLine x (a*x 1)

theorem entryPoint_mem (hx : x ∈ RatioBand.strip a b) : entryPoint a x ∈ RatioBand.strip a b :=
  segment_maps hx (left_mem_Icc.mpr ((segment_mem hx).1.trans (segment_mem hx).2))

theorem entryPoint_ratio (hx : x ∈ RatioBand.strip a b) :
    entryPoint a x 0 / entryPoint a x 1 = a := by
  rw [entryPoint,incomingLine_point]
  exact mul_div_cancel_right₀ a (zero_lt_one.trans_le (strip_iff.mp hx).1.1).ne'

theorem RayDomain.line_input (h : RayDomain n (RatioBand.strip a b) f)
    (hx : x ∈ RatioBand.strip a b) :
    IntegrableOn (weightedSum n (5/6) (normal f) ∘ incomingLine x) (segment a b x) := by
  have hv := weighted_cont (f:=normal f) (n:=n)
    (fun y hy => normal_reg (h.smooth y hy) (by simp)) (show (0:ℝ)≤5/6 by norm_num)
  exact (hv.comp (incomingLine_continuous x).continuousOn (segment_maps hx)).integrableOn_compact
    isCompact_Icc

theorem RayDomain.line_transport (h : RayDomain n (RatioBand.strip a b) f)
    (hx : x ∈ RatioBand.strip a b)
    (he : (∫ t in segment a b x, weightedSum n (5/6) (normal f) (incomingLine x t)) ≤ A) :
    sumSq n f x ≤ 2 * sumSq n f (entryPoint a x) + crossRate n * A := by
  have hi : Integrable (fiber (crossWeight (RatioBand.strip a b) n f) (separate x).2) volume := by
    rw [crossWeight,fiber_eq _ hx]
    exact (h.line_input hx).integrable_indicator measurableSet_Icc
  have hp : MapsTo (incomingLine x) (Icc (a*x 1) (x 0)) (RatioBand.strip a b) :=
    (segment_maps hx).mono_left (Icc_subset_Icc_right (segment_mem hx).2)
  have ht (I : List Slot) (hI : I ∈ bundle n) :=
    h.cross_word (segment_mem hx).1 hp hi ((mem_bundle _ _).mp hI)
  apply (Finset.sum_le_sum ht).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  rw [across,fiberTotal,crossWeight,fiber_eq _ hx,integral_indicator
    (show MeasurableSet (segment a b x) from measurableSet_Icc)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (crossRate_nonneg n))
  apply le_of_eq
  simp only [Function.comp_apply,crossRate,productConstant]
  ring

theorem SmoothPiece.second_domain (h : SmoothPiece M E n (RatioBand.strip a b))
    (hk : k ≤ n) (i : Slot) : RayDomain k (RatioBand.strip a b) (second M E i) := by
  have hd := h.entry_domain (fun _ hy => (strip_iff.mp hy).1.2) .Bm
  refine ⟨h.compact,hd.patch_mem,hd.annulus,?_⟩
  intro x hx
  have hv := (h.reserve hx).weaken hk
  have hw := contDiffAt_pi.mp hv.W_reg i.succ
  change ContDiffAt ℝ _ (fun y => W M E y i.succ - if i = 1 then correction M E y else 0) x
  by_cases hi : i = 1
  · simpa only [hi,↓reduceIte] using hw.sub hv.P_reg
  simpa only [hi,↓reduceIte,sub_zero] using hw

end Vacuum.Geometry.Spin.Spherical.Calc
