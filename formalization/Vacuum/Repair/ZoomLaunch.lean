module

public import Vacuum.Repair.DilationConstraints
public import Vacuum.Geometry.RepairLaunch

/-!
# Launch-ready spatial data on the core and every centered annular ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

structure Ready (m : ℕ) (R e : ℝ) (A : Data) : Prop where
  size : LocalData (m+7) R e A
  constraints : Constrained 0 R A

variable {A D : Data} {r a L d α C R : ℝ} {s : Set Space} {m n : ℕ} {p : Space}

lemma sample_smooth (h : A.Smooth) (i : Block) : ContDiff ℝ ∞ (sample A i) := by
  rcases i with ⟨_|_,i,j⟩
  · exact (h.sub Data.smooth_flat).g i j
  exact h.K i j

lemma local_zoom (h : A.Smooth) (hj : LaunchJets m C r s A)
    (hp : ∀ x, ‖x‖ ≤ 5/4*R → x+p ∈ s) (hn : n ≤ m+1) :
    LocalData n R C (zoom r p A) := by
  have hs := h.sub Data.smooth_flat
  refine ⟨fun _ _ i => (sample_smooth (zoom_smooth h ..) i).contDiffAt,?_⟩
  rintro x hx ⟨_|_,i,j⟩ w hw
  · change |jet w ((zoom r p A - Data.flat).met i j) x| ≤ C
    rw [zoom_g_error,move_jet (dilate_smooth (hs.g _ _) _ _)]
    exact hj.g i j w (by omega) _ (hp x hx)
  change |jet w ((zoom r p A).curv i j) x| ≤ C
  rw [zoom_k_error,move_jet (dilate_smooth (hs.K _ _) _ _)]
  exact hj.K i j w (by omega) _ (hp x hx)

lemma constrained_zoom (h : SpatialRepair m α d a L C D A)
    (hp : ∀ x, ‖x‖ < R → ‖point r p x‖ < L) : Constrained 0 R (zoom r p A) :=
  fun x hx => zoom_vacuum h.smooth _ _ _ (h.vacuum _ (hp x (by simpa using hx)))

theorem ready_core {M : ℝ} (h : SpatialRepair (n+6) α d a L C D A)
    (ha : 0 < a) (hM : 1 ≤ M) (hB : a*(1000*M) ≤ L/2) :
    Ready n (300*M) C (zoom a 0 A) := by
  refine ⟨local_zoom h.smooth (h.core_ball ha hB) ?_ le_rfl,constrained_zoom h ?_⟩
  · intro x hx
    change ‖x+0‖ < 1000*M
    rw [add_zero]
    linarith
  intro x hx
  rw [point,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  nlinarith [mul_lt_mul_of_pos_left hx ha]

theorem ready_annular (h : SpatialRepair (n+6) α d a L C D A)
    (ha : 0 < a) (hr : a ≤ r) (hr' : r < L/2) (hp : ‖p‖ = 1) :
    Ready n (3/16) C (zoom r p A) := by
  refine ⟨local_zoom h.smooth (h.centered hr hr' hp) ?_ le_rfl,constrained_zoom h ?_⟩
  · intro x hx
    change ‖x+p-p‖ < 1/4
    rw [add_sub_cancel_right]
    linarith
  intro x hx
  have ht : ‖x+p‖ < 2 := by linarith [norm_add_le x p]
  rw [point,norm_smul,Real.norm_eq_abs,abs_of_pos (ha.trans_le hr)]
  linarith [mul_lt_mul_of_pos_left ht (ha.trans_le hr)]

end Einstein
end Vacuum.Repair
