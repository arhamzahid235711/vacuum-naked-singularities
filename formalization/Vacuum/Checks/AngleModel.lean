module
public import Vacuum.Checks.AngleCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An actual instance on the complete input domain -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.AngularAudit
open Meridian Zonal

def metric (d : ℝ) : Profile := ⟨fun _ => -max d 0,fun _ => 0,fun _ => 0⟩
def chart : Relabel := ⟨id,fun _ => 1,fun _ => 0,fun _ => 0⟩
def drift : Drift := ⟨fun _ => 0,fun _ => 0⟩
def Y (k : ℕ) (d : ℝ) (x : Inputs) : Angles :=
  ⟨metric d,synthTwist (k-1) x.1,chart,drift⟩

theorem metric_regular (d : ℝ) : (metric d).Regular :=
  ⟨continuousOn_const,continuousOn_const,continuousOn_const,fun _ _ => hasDerivAt_const _ _,
    fun _ _ => hasDerivAt_const _ _⟩

theorem chart_regular : chart.Regular :=
  ⟨continuousOn_id,fun _ h => h,fun _ h => h,fun _ _ => zero_lt_one,
    fun _ _ => hasDerivAt_id' _,fun _ _ => hasDerivAt_const _ _⟩

theorem drift_regular : drift.Regular := fun _ _ => hasDerivAt_const _ _

theorem metric_control (k n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), MetricControl k n (metric d) (M*d) := by
  obtain ⟨v,hv⟩ := smooth_record (k+2) (f := fun _ => 1) contDiff_const
  refine ⟨metricScale k n * ‖v‖,mul_nonneg (metricScale_nonneg _ _) (norm_nonneg _),?_⟩
  filter_upwards [eventually_mem_nhdsWithin,small_times ‖v‖ zero_lt_one] with d hd hh
  change 0 < d at hd
  have hn : ‖(-d) • v‖ = ‖v‖*d := by
    rw [norm_smul,norm_neg,Real.norm_of_nonneg hd.le,mul_comm]
  refine ⟨metric_regular d,fun _ _ => rfl,(-d) • v,?_,hn.trans_le hh,?_⟩
  · simpa [metric,max_eq_left hd.le] using hv.scale (-d)
  rw [hn,mul_assoc]

variable {k n l : ℕ} {M d : ℝ} {u : Twist} {v z : Coeff}

theorem recorded (hk : 8 ≤ k) (d : ℝ) (v c : Coeff) : Target k v (Y k d (inputs v c)).z := by
  unfold Y inputs
  dsimp only
  rw [← synth_lower,Nat.sub_add_cancel (by omega)]
  exact synth_target (by omega) _

theorem angular (hk : 8 ≤ k) (hd : SmallBall d) (hm : MetricControl k n (metric d) (M*d))
    (ε r s : ℝ) (z : Coeff) :
    AngularData k n (F k M d ε) (U k d) (G k d) (Y k d) z r d s := by
  refine ⟨cuts hk hd _ _ _ _,?_,fun _ _ => hm,continuousOn_const,continuous_snd.continuousOn,
    ?_,?_,?_,?_,fun _ _ => drift_regular,fun v c _ => recorded hk d v c⟩
  · exact fun _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl,by intros; simp [Y,chart,drift,U,Data.P],rfl,rfl⟩
  · exact fun _ _ v => series_represents (by omega) v
  · intro x _
    refine ⟨chart_regular,⟨0,le_rfl,?_,?_⟩,?_⟩
    · simp [Y,chart]
    · simp [F]
    simp [F,Audit.round]
  · simp [Charts.TargetBound,F,Audit.round]
  exact fun _ _ _ _ => (neg_one_mul _).symm

theorem instance_exists (hk : 8 ≤ k) (n : ℕ) (z : Coeff) (r L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ RayLimits (F k M) z r ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
        AngularData k n (F k M d ε) (U k d) (G k d) (Y k d) (ε • z) (r*ε) d (L*ε) ∧
        ∀ x ∈ domain (ε • z) (r*ε) d,
          (F k M d ε x).metricError ≤ M*(ε^2+d+ε^2*d) := by
  obtain ⟨M,hM,hm⟩ := metric_control k n
  refine ⟨M,hM,radii hk M z r,?_⟩
  filter_upwards [ball_small,hm] with d hd hh
  exact Eventually.of_forall fun ε =>
    ⟨angular hk hd hh _ _ _ _,fun _ _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [hd.pos]) hM⟩

theorem solutions (hk : 8 ≤ k) (l : ℕ) (h : Target k z u) {r : ℝ} (hr : 0 < r) :
    ∃ M, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F k M d ε) (U k d) (G k d) (Y k d) (u.scale ε) (ε • z) (r*ε) d := by
  obtain ⟨M,hM,hA,hH⟩ := instance_exists hk (l/2) z r ‖z‖
  exact ⟨M,angular_solutions hk h hr le_rfl hM hH hA⟩

end Vacuum.Fixed.AngularAudit
