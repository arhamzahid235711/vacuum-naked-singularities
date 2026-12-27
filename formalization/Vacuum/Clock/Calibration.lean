module

public import Vacuum.Clock.Moving
public import Vacuum.Band.FlatPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clock calibration on a positive-area patch

On the stereographic square the limiting clock is 2t − 1/2.
The approximants add a multiple of the first angular coordinate.
The crossing graph on each target band is genuinely nonconstant.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace Vacuum.Clock.Calibration
open Geometry Band

def patch : Set Label := closedBall 0 1

theorem compact_patch : IsCompact patch := isCompact_closedBall _ _

theorem convex_patch : Convex ℝ patch := convex_closedBall _ _

theorem zero_mem : (0:Label) ∈ patch := mem_closedBall_self zero_le_one

theorem interior_pos : 0 < volume (interior patch) :=
  isOpen_interior.measure_pos volume ⟨0,ball_subset_interior_closedBall (mem_ball_self
    (by norm_num : (0:ℝ) < 1))⟩

theorem patch_bound {x : Label} (hx : x ∈ patch) : |x 0| ≤ 1 := by
  have hh : ‖x‖ ≤ 1 := by simpa [patch,mem_closedBall] using hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x _).trans hh

def tilt : Row Label :=
  (ContinuousLinearMap.proj (0:Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ Label)

def row (a : ℝ) : Row Label :=
  (2:ℝ) • ContinuousLinearMap.fst ℝ ℝ Label + a • tilt

def clock (a : ℝ) (z : ℝ × Label) : ℝ := row a z - 1/2

theorem expression (a : ℝ) (z : ℝ × Label) :
    clock a z = 2*z.1 + a*z.2 0 - 1/2 := rfl

theorem derivative (a : ℝ) : fderiv ℝ (clock a) = fun _ => row a :=
  funext fun _ => ((row a).hasFDerivAt.sub_const _).fderiv

theorem higher (a : ℝ) : hessian (clock a) = 0 := by
  unfold hessian
  rw [derivative]
  exact fderiv_const _

theorem valid {a : ℝ} (ha : |a| ≤ 1/8) : Valid patch 2 3 (clock a) := by
  have hb (x : Label) (hx : x ∈ patch) : |a * x 0| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (patch_bound hx)).trans ha
  refine ⟨convex_patch,by norm_num,by norm_num,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [expression]
    dsimp only
    linarith [(abs_le.mp (hb x hx)).2]
  · intro x hx
    rw [expression]
    dsimp only
    linarith [(abs_le.mp (hb x hx)).1]
  · exact fun _ _ => ((row a).contDiff.sub contDiff_const).contDiffAt
  · intro z _
    rw [derivative]
    change (2:ℝ) ≤ 2*1+a*(0:Label) 0
    simp
  intro z _
  rw [derivative]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun w => ?_)
  have h₁ : |w.1| ≤ ‖w‖ := by rw [← Real.norm_eq_abs,Prod.norm_def]; exact le_max_left _ _
  have h₂ : |w.2 0| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact (norm_le_pi_norm _ _).trans (le_max_right _ _)
  change ‖2*w.1+a*w.2 0‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul ha h₂ (abs_nonneg _) (by norm_num),norm_nonneg w]

def amplitude (i : ℕ) : ℝ := (1 / (i+1:ℝ)) / 8

theorem bounds (i : ℕ) : 0 < amplitude i ∧ |amplitude i| ≤ 1/8 := by
  have hp : 0 < amplitude i := by unfold amplitude; positivity
  refine ⟨hp,?_⟩
  rw [abs_of_pos hp]
  have h : 1/(i+1:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  unfold amplitude
  linarith

theorem limit : Tendsto amplitude atTop (𝓝 0) := by
  simpa only [zero_div] using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 8

theorem stable :
    Stable atTop patch 2 3 (fun i => clock (amplitude i)) (clock 0) := by
  refine ⟨compact_patch,valid (by norm_num),Eventually.of_forall fun i => valid (bounds i).2,
    ?_,?_,?_⟩
  · apply tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp limit ε he] with i hi z hz
    rw [Real.dist_eq,sub_zero] at hi
    rw [Real.dist_eq,expression,expression]
    have hw : 2*z.1 + 0*z.2 0 - 1/2 - (2*z.1 + amplitude i*z.2 0 - 1/2) =
        -(amplitude i*z.2 0) := by ring
    rw [hw,abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (patch_bound hz.2)).trans_lt hi
  · have hrow : Continuous row := by unfold row; fun_prop
    apply tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (hrow.continuousAt.tendsto.comp limit) ε he]
      with i hi z _
    rw [derivative,derivative,dist_comm]
    exact hi
  refine (tendstoUniformlyOn_iff (α := Hess Label ℝ)).mpr (fun ε he => ?_)
  filter_upwards with i z _
  rw [higher,higher,dist_self]
  exact he

def middle (_ : Label) : ℝ := 1/2

theorem moving_front (a : ℝ) (y : Label) :
    imageCut (clock a) middle y = 1/2 + a*y 0 := by
  rw [imageCut,expression]
  unfold middle
  dsimp only
  ring

theorem moves (i : ℕ) :
    ∃ x ∈ patch, ∃ y ∈ patch,
      imageCut (clock (amplitude i)) middle x < imageCut (clock (amplitude i)) middle y := by
  refine ⟨0,zero_mem,FlatCone.basis 0,?_,?_⟩
  · simp [patch,mem_closedBall,FlatCone.basis,Pi.norm_single]
  rw [moving_front,moving_front]
  simpa [FlatCone.basis] using (bounds i).1

end Vacuum.Clock.Calibration
