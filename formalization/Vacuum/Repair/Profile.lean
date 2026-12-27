module

public import Vacuum.Repair.JointDerivative

/-!
# The actual two-sided limit, initial values and uniform scaled estimates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

open Direction

variable {ι : Type*} [Fintype ι] {m : ℕ} {R r T t : ℝ} {U : Field ι} {L : Law ι r}

namespace Law
variable (L)

def profile (R T : ℝ) (U : Field ι) (t : ℝ) : Field ι :=
  fun i => extract (T := T) (L.sample R U i) t

def velocity (R T : ℝ) (U : Field ι) (t : ℝ) : Field ι :=
  fun i => extract (T := T) (L.slope R U i) t

lemma sample_origin (R T : ℝ) (U : Field ι) (i : ι) :
    ThroughZero (T := T) (L.sample R U i) := fun _ _ _ _ => rfl

lemma slope_origin (R T : ℝ) (U : Field ι) (i : ι) :
    ThroughZero (T := T) (L.slope R U i) := fun _ _ _ _ => rfl

end Law

namespace Launch

variable (H : Launch L m R T U)

include H

theorem sample_steady (i : ι) : Steady (T := T) (L.sample R U i) := fun w => H.sample_steps w i

theorem profile_tends (ht : |t| ≤ T) (i : ι) (w : Word) (x : Space) :
    Tendsto (fun n => jet w (L.state R U ((ofTime t).locate n ht) i) x) (refining : Filter ℕ)
      (𝓝 (jet w (L.profile R T U t i) x)) :=
  (H.sample_steady i).jet_tends ht w x

theorem state_tends (ht : |t| ≤ T) (x : Space) :
    Tendsto (fun n => atPoint (L.state R U ((ofTime t).locate n ht)) x)
      (refining : Filter ℕ) (𝓝 (atPoint (L.profile R T U t) x)) :=
  tendsto_pi_nhds.mpr fun i => H.profile_tends ht i [] x

theorem profile_initial : L.profile R T U 0 = U := by
  have ht : |(0:ℝ)| ≤ T := by rw [abs_zero]; exact H.time.le
  funext i x
  have hh := H.profile_tends ht i [] x
  simp only [Law.state,locate,count_zero,Law.path_zero,jet_nil] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

theorem profile_slice (ht : |t| ≤ T) : Slice R (L.profile R T U t) := by
  refine ⟨fun i => (H.sample_steady i).extract_smooth ht,fun i x hx => ?_⟩
  exact tendsto_nhds_unique (H.profile_tends ht i [] x)
    (tendsto_const_nhds.congr' (.of_forall fun n =>
      ((H.slice ((ofTime t).locate n ht).valid).outside i _ hx).symm))

theorem profile_range (ht : |t| ≤ T) (x : Space) :
    ‖atPoint (L.profile R T U t) x‖ ≤ r :=
  le_of_tendsto' (H.state_tends ht x).norm fun n =>
    H.values ((ofTime t).locate n ht).valid x

theorem profile_bound (ht : |t| ≤ T) (i : ι) (w : Word) (hw : w.length+2 ≤ m) (x : Space) :
    |jet w (L.profile R T U t i) x| ≤ embedding R * L.factor m R 1 T * size m U := by
  rw [mul_assoc]
  apply le_of_tendsto' (H.profile_tends ht i w x).abs
  intro n
  have hn := ((ofTime t).locate n ht).valid
  exact ((H.slice hn).sup H.space w hw i x).trans
    (mul_le_mul_of_nonneg_left (H.bounded hn) (embedding_nonneg R))

theorem velocity_derivative (i : ι) (w : Word) {z : Event} (hz : z ∈ slab T) :
    HasFDerivAt (fun u : Event => jet w (L.profile R T U u.1 i) u.2)
      (combine (jet w (L.velocity R T U z.1 i) z.2)
        (fun k => jet (k::w) (L.profile R T U z.1 i) z.2)) z := by
  have hf := H.sample_steady i
  have hg := H.slope_steady i
  have h₀ := L.sample_origin R T U i
  have h₁ := L.slope_origin R T U i
  have ht : |z.1| ≤ T := (show |z.1| < T from hz).le
  have he := combined_derivative hf hg h₀ h₁ w (H.derivative_law i w) hz
  simp only [Law.velocity,Law.profile,hf.extract_jet ht,hg.extract_jet ht]
  apply he.congr_of_eventuallyEq
  filter_upwards [slab_near hz] with y hy
  rw [hf.extract_jet (show |y.1| < T from hy).le]
  rfl

end Launch

end Wave
end Vacuum.Repair
