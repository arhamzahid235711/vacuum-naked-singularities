module
public import Vacuum.Checks.AngleReturn
public import Vacuum.Fixed.AngularSolutions
public import Vacuum.Fixed.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact scalar trials and ray bounds for the audit example -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.AngularAudit
open Meridian Zonal

def U (k : ℕ) (d : ℝ) (x : Inputs) : Cut :=
  ⟨W k d x 0,W k d x 1,W k d x 2,fun t => ⟨old k d x t+2,-max d 0,0,0,0,0,0⟩⟩

def F (k : ℕ) (M : ℝ) : Family := fun d _ x =>
  ⟨array (k+1) (G k d x),array 2 (W k d x 0),Audit.round,M*d,0,0⟩

structure SmallBall (d : ℝ) : Prop where
  pos : 0 < d
  size : d ≤ 1/256
  zero : chartBound 0 * d ≤ 1/256
  one : chartBound 1 * d ≤ 1/256

theorem small_times (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), a*d ≤ b := by
  have ht : Tendsto (fun d : ℝ => a*d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun d : ℝ => a*d) from by fun_prop).tendsto 0
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact (ht.eventually_lt_const hb).mono fun _ h => h.le

theorem ball_small : ∀ᶠ d in 𝓝[>] (0:ℝ), SmallBall d := by
  have hp : (0:ℝ) < 1/256 := by norm_num
  filter_upwards [eventually_mem_nhdsWithin,small_times 1 hp,small_times (chartBound 0) hp,
    small_times (chartBound 1) hp] with d hd hl hz ho
  exact ⟨hd,by simpa using hl,hz,ho⟩

variable {k : ℕ} {d : ℝ} {v c : Coeff}

theorem input_eq (k : ℕ) (d : ℝ) (x : Inputs) : (U k d x).input = old k d x := by
  funext t
  exact add_sub_cancel_right _ _

theorem change (k : ℕ) (d : ℝ) (x : Inputs) (t : ℝ) :
    G k d x t = (U k d x).expansion t - 2 := by
  rw [Cut.expansion,Data.changed_eq _ _ _ _ _ (by simp [Data.h,Data.P,U])]
  dsimp only [G,Function.comp,returnFn,U,Data.h,Data.P,Data.D,Data.P₁,lap,old,lapW,slope]
  rw [neg_mul_neg]
  ring

theorem small (hk : 8 ≤ k) (hd : SmallBall d) (v c : Coeff) (hc : ‖c‖ ≤ d) :
    (U k d (inputs v c)).Trial (G k d (inputs v c)) (1/256) := by
  let x := inputs v c
  have hm := W_lap hk d x
  refine ⟨⟨hm.val,hm.slope,hm.first,series_deriv (by omega) _⟩,series_invariant _ _,
    hm.lap,by rw [input_eq]; exact old_cont hk _ _,
    (G_bound hk v c hc).cont,?_,fun t _ => change k d x t⟩
  intro t ht
  have ht' : t ∈ heights := Ioo_subset_Icc_self ht
  have hC := (old_rep hk d v c).uniform (by omega) (old_cont hk _ _) (old_even hk _ _) t ht'
  have hW := W_bound hk v c hc
  have hw := hW.uniform (by omega) t ht'
  have h₁ : |W k d x 1 t| ≤ 1/256 := by
    apply (series_bound (by omega) (P d x.2) t ht').trans
    exact (mul_le_mul_of_nonneg_left ((P_bound d x.2).trans ((lower_norm 0 c).trans hc))
      (chartBound_nonneg 1)).trans hd.one
  have hu : |√(R t)*W k d x 1 t| ≤ 1/256 := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.sqrt_le_one.mpr (by unfold R; nlinarith))).trans h₁
  unfold Data.small
  refine ⟨by norm_num,?_,?_,?_,by norm_num [U],hw.trans hd.zero,hu,?_,?_,?_⟩
  · simp only [U,add_sub_cancel_right]
    exact hC.trans ((mul_le_mul_of_nonneg_left hc (chartBound_nonneg 0)).trans hd.zero)
  · simpa [U,abs_of_pos hd.pos,max_eq_left hd.pos.le] using hd.size
  all_goals norm_num [U,Data.D,Data.P,Data.P₁,lap]

theorem witness {z : Coeff} {r : ℝ} {x : Inputs} (hx : x ∈ domain z r d) :
    ∃ v c, x = inputs v c ∧ ‖c‖ ≤ d := by
  obtain ⟨x,y⟩ := x
  obtain ⟨⟨v,_,hx⟩,⟨c,hc,hy⟩⟩ := hx
  refine ⟨v,c,Prod.ext hx.symm hy.symm,?_⟩
  simpa [Metric.mem_closedBall,dist_zero_right] using hc

theorem cuts (hk : 8 ≤ k) (hd : SmallBall d) (M ε r : ℝ) (z : Coeff) :
    TrialCuts k (F k M d ε) (U k d) (G k d) z r d := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,c,rfl,hc⟩ := witness hx
    exact ⟨_,le_rfl,small hk hd v c hc⟩
  · intro v c hx
    have hc := (inputs_mem.mp hx).2
    refine ⟨?_,(array_spec (G_bound hk v c hc)).1,
      (array_spec ((W_bound hk v c hc).lower_order (by omega : 2 ≤ k+3))).1⟩
    rw [input_eq]
    exact old_rep hk d v c
  intro x hx
  apply compact_uniform (f := G k d) (domain_compact _ _ _) _ hx
  have hh : Continuous returnFn := by unfold returnFn; fun_prop
  have hw : ContinuousOn (fun p : Inputs × ℝ => W k d p.1 0 p.2)
      (domain z r d ×ˢ heights) :=
    series_joint (S := domain z r d ×ˢ heights) (t := Prod.snd) (m := k+2) (j := 0) (by omega) (v := fun p => P d p.1.2)
      (by fun_prop) continuous_snd.continuousOn (fun _ hp => hp.2)
  exact hh.comp_continuousOn hw

theorem radii (hk : 8 ≤ k) (M : ℝ) (z : Coeff) (r : ℝ) :
    RayLimits (F k M) z r := by
  refine ⟨⟨factor k,factor_small k,?_⟩,?_⟩
  · exact Eventually.of_forall fun d _ hb => Eventually.of_forall fun _ x hx => by
      obtain ⟨v,c,rfl,hc⟩ := witness hx
      exact (array_spec (G_bound hk v c hc)).2.trans hb.le
  exact Eventually.of_forall fun _ _ hb => Eventually.of_forall fun _ _ _ => hb.le

end Vacuum.Fixed.AngularAudit
