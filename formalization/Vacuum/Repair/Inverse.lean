module

public import Vacuum.Repair.Geometric

/-!
# Exact Newton inversion and the weighted value/derivative estimates
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

def valueFactor (m : ℕ) (d α : ℝ) (w : Word) :=
  largeFactor d w * outerSum (-power d w) + factor m d α α w * innerSum α

variable {m : ℕ} {d α a K t s r : ℝ} {f : Scalar}

namespace Input

variable (h : Input m α d a K f)
include h

theorem piece_bound (hs : 0 < s) (w : Word) (hw : w.length ≤ m+2)
    (x : Space) (n : ℕ) (hr : 0 < r) (hrx : r ≤ radius a x) :
    |jet w (piece s f n) x| ≤ largeFactor d w * K * large s n ^ (-power d w) +
      factor m d α α w * K * r ^ (-(power d w + α)) * small s (n+1) ^ α := by
  rw [piece_jet hs h.continuous]
  apply (abs_add_le _ _).trans
  apply add_le_add (h.uniform (large_pos hs n) w x)
  apply (h.smallPower (small_pos hs _) w hw x).trans
  rw [mul_assoc (factor m d α α w * K) _ _, mul_comm (r ^ (-(power d w + α)))]
  have ha := h.exponent
  have hb := power_pos h.weight w
  have hn := mul_nonneg (factor_nonneg h.weight_lt m α α w) h.data.nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hrx (by linarith))
    (Real.rpow_nonneg (small_pos hs _).le _)) hn

theorem series (hs : 0 < s) : JetSeries (m+2) (piece s f) := by
  refine ⟨fun n => contDiff_infty.mp (piece_smooth hs h.continuous n) _, ?_⟩
  intro w hw
  have hh := both_sum hs (neg_neg_of_pos (power_pos h.weight w)) h.exponent
    (largeFactor d w * K) (factor m d α α w * K * a ^ (-(power d w + α)))
  exact ⟨_,hh.summable,fun n x => h.piece_bound hs w hw x n h.core (le_radius a x)⟩

theorem total_eq (hs : 0 < s) :
    JetSeries.total (piece s f) [] = potential f := by
  funext x
  exact tendsto_nhds_unique ((h.series hs).limit x)
    (potential_limit hs h.continuous h.compact x)

theorem regular : ContDiff ℝ (m+2:ℕ) (potential f) := by
  rw [← h.total_eq one_pos]
  exact (h.series one_pos).contDiff

theorem solves : lap (potential f) = f := by
  rw [← h.total_eq one_pos]
  funext x
  exact tendsto_nhds_unique ((h.series one_pos).lap_limit (by omega) x)
    (lap_limit one_pos h.continuous h.compact x)

theorem hasSum (hs : 0 < s) (w : Word) (hw : w.length ≤ m+2) (x : Space) :
    HasSum (fun n => jet w (piece s f n) x) (jet w (potential f) x) := by
  rw [← h.total_eq hs]
  exact (h.series hs).jets_sum w hw x

theorem value (w : Word) (hw : w.length ≤ m+2) (x : Space) :
    |jet w (potential f) x| ≤ valueFactor m d α w * K * radius a x ^ (-power d w) := by
  have hr := radius_pos h.core x
  apply (both_bound (h.hasSum hr w hw x) hr (neg_neg_of_pos (power_pos h.weight w))
    h.exponent _ _ (fun n => h.piece_bound hr w hw x n hr le_rfl)).trans
  have he : radius a x ^ (-(power d w + α)) * radius a x ^ α =
      radius a x ^ (-power d w) := by
    rw [← Real.rpow_add hr]; ring_nf
  unfold valueFactor
  apply le_of_eq
  linear_combination factor m d α α w * K * innerSum α * he

end Input
end Vacuum.Repair.Newton
