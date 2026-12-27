module

public import Vacuum.Repair.TimeCoefficient
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The two-sided limit is a smooth solution of the quasilinear Cauchy problem
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {m : ℕ} {R r T t : ℝ} {U : Field ι} {L : Law ι r}

namespace Launch
variable (H : Launch L m R T U)
include H

theorem inRange : InRange R r (L.profile R T U) := by
  have h0 (t : ℝ) (ht : ¬ |t| ≤ T) : L.profile R T U t = 0 := by
    funext i x
    simp [Law.profile,extract,ht]
  constructor
  · intro t
    by_cases ht : |t| ≤ T
    · exact H.profile_slice ht
    rw [h0 t ht]
    exact ⟨fun _ => contDiff_const,fun _ _ _ => rfl⟩
  intro t x
  by_cases ht : |t| ≤ T
  · exact H.profile_range ht x
  rw [h0 t ht]
  change ‖(0 : State ι)‖ ≤ r
  rw [norm_zero]
  exact L.radius.le

theorem time_order (n : ℕ) : JointField n T (L.profile R T U) := by
  induction n with
  | zero =>
    intro i
    refine ⟨fun t => (H.inRange.slices t).smooth i, fun w z hz => ?_⟩
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨slab T, slab_near hz, fun y hy => (H.solves i w hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro i
    refine ⟨(ih i).slices, fun w z hz=> ?_⟩
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    let V := L.profile R T U
    let F : Fields ℝ := partJet w (fun t=>L.equation R (V t) i)
    let Y (k) : Fields ℝ := partJet (k::w) (fun t=>V t i)
    refine ⟨fun y => combine (joint F y) (fun k=>joint (Y k) y),
      ⟨slab T, slab_near hz,fun y hy=> H.solves i w hy⟩, ?_⟩
    exact Joint.combine_regular (F:=F) (Y:=Y) ((H.inRange.equation ih L i).jets w)
      (fun k=> (ih i).jets (k::w)) hz

theorem smooth (i : ι) (w : Word) (z : Event) (hz : z ∈ slab T) :
    ContDiffAt ℝ ∞ (fun y : Event => jet w (L.profile R T U y.1 i) y.2) z :=
  contDiffAt_infty.mpr fun n => (H.time_order n i).jets w z hz

theorem time_deriv (ht : |t| < T) (i : ι) (w : Word) (x : Space) :
    HasDerivAt (fun s => jet w (L.profile R T U s i) x)
      (jet w (L.equation R (L.profile R T U t) i) x) t := by
  have he := (H.solves i w (z := (t,x)) ht).comp_hasDerivAt (f:=fun s=> (s,x)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))
  rw [combine_apply] at he
  simpa [Function.comp_def,spatialLinear] using he

end Launch

def Law.system (L : Law ι r) (V : Field ι) : Field ι := fun i x =>
  (∑ j, ∑ k, L.A k i j (atPoint V x) * diff k (V j) x) + L.B i (atPoint V x)

theorem Law.interior (L : Law ι r) (hR : 0 < R) (V : Field ι) (i : ι) {x : Space}
    (hx : ‖x‖ ≤ R/2) : L.equation R V i x = L.system V i x := by
  simp [equation,system,row,forcing,gate_inside (half_pos hR) hx]

theorem Launch.interior (H : Launch L m R T U) (ht : |t| < T) (i : ι) {x : Space}
    (hx : ‖x‖ ≤ R/2) :
    HasDerivAt (fun s => L.profile R T U s i x) (L.system (L.profile R T U t) i x) t :=
  L.interior H.space (L.profile R T U t) i hx ▸ H.time_deriv ht i [] x


end Wave
end Vacuum.Repair
