module

public import Vacuum.Geometry.TraceWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Removal of the value weight for the trace list. The ordinary normal
derivative retains w^(1/3) but its primitive is bounded on the full
incoming segment, independently of how close a point is to u=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell
open scoped Topology

variable {n k : ℕ} {M : Lorentz} {E : Tetrad} {a b B A : ℝ}
  {f : Scalar} {x : Vec}

theorem RayDomain.line_lighter (h : RayDomain k (RatioBand.strip a b) f)
    (ha : -1 ≤ a) (hb : b ≤ 1/3) (hx : x ∈ RatioBand.strip a b) (hA : 0 ≤ A)
    (he : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → weightedSum k (2/3) (normal f) y ≤ A) :
    sumSq k f x ≤ 2*sumSq k f (entryPoint a x) + crossRate k * (4*A) := by
  have hu : IntegrableOn (fun _ => A) (segment a b x) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply h.line_transport hx
  apply (integral_mono_ae (h.line_input hx) hu ?_).trans
  · rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (line_width ha hb hx) hA
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem (show MeasurableSet (segment a b x) from measurableSet_Icc),
    ae_restrict_of_ae hz] with t ht hn
  have hy := segment_maps hx ht
  have hp : incomingLine x t 0 ≠ 0 := by simpa
  exact (mul_le_mul_of_nonneg_right (mag_anti (h.annulus _ hy hp)
    (show (2/3:ℝ) ≤ 5/6 by norm_num)) (sumSq_nonneg ..)).trans (he _ hy hp)

theorem RayDomain.trace_value (h : RayDomain k (RatioBand.strip a b) f)
    (ha : -1 ≤ a) (hu : a ≤ -(1/2)) (hb : b ≤ 1/3)
    (hx : x ∈ RatioBand.strip a b) (hA : 0 ≤ A)
    (he : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 →
      weightedSum k (1/3) f y + weightedSum k (2/3) (normal f) y ≤ A) :
    sumSq k f x ≤ (4 + 4*crossRate k)*A := by
  have hp : entryPoint a x 0 ≠ 0 := by
    intro hz
    have h₀ := entryPoint_ratio hx
    rw [hz,zero_div] at h₀
    linarith
  have hh := (le_add_of_nonneg_right (weightedSum_nonneg ..)).trans
    (he _ (entryPoint_mem hx) hp)
  have ht := (mul_le_mul_of_nonneg_right (entry_weight hu hx)
    (sumSq_nonneg k f (entryPoint a x))).trans hh
  apply (h.line_lighter ha hb hx hA
    (fun y hy hn => (le_add_of_nonneg_left (weightedSum_nonneg ..)).trans (he y hy hn))).trans
  linarith only [ht]

theorem U1.domain (h : SmoothPiece M E n (RatioBand.strip a b)) (t : U1) (hk : k ≤ n) :
    RayDomain k (RatioBand.strip a b) (t.deviation M E) := by
  have hd := h.entry_domain (fun _ hy => (strip_iff.mp hy).1.2) .Bm
  exact ⟨h.compact,hd.patch_mem,hd.annulus,fun _ hx => t.deviation_regular ((h.reserve hx).weaken hk)⟩

end Vacuum.Geometry.Spin.Spherical.Calc
