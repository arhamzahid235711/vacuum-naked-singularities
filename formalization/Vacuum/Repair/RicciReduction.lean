module

public import Vacuum.Repair.HarmonicConnection

/-!
# Exact decomposition of Ricci into gauge, wave and quadratic terms
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def box4 (q : Quads) (f : Scalar4) (x : Vec) :=
  ∑ k, ∑ l, upper k l q * P k (P l f) x

variable {T R : ℝ} {p : Space} {U : Column Entry} {x : Vec}

namespace Reduced
variable (h : Reduced T p R U)
include h

omit h in
lemma gauge_value (i : Four) (x : Vec) : gauge U i x =
    ∑ k, ∑ l, upper k l (current U x) * christ i k l (datum U x) := rfl

lemma gauge_partial (hx : x ∈ h.M.domain) (a i : Four) :
    P a (gauge U i) x = ∑ k, ∑ l,
      (raisedD a k l (datum U x) * christ i k l (datum U x) +
        upper k l (current U x) * P a (lc h.M i k l) x) := by
  let f k l := fun y => upper k l (current U y) * christ i k l (datum U y)
  have hu (k l) := (smooth_upper (h.good_at hx).signature k l).comp x (h.current_reg hx)
  have hc (k l) := (smooth_christ i k l).contDiffAt.comp x (h.datum_smooth hx)
  have hf (k l) : ContDiffAt ℝ ∞ (f k l) x := (hu k l).mul (hc k l)
  change P a (fun y => ∑ k, ∑ l, f k l y) x = _
  rw [P_sum a (f:=fun k y => ∑ l, f k l y) (fun k => ContDiffAt.sum fun l _ => hf k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P_sum a (hf k)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [P_congr a (h.lc_agree hx i k l),← h.inv_partial hx]
  exact P_mul a (hu k l) (hc k l)

theorem ricci_identity (hx : x ∈ h.M.domain) (i j : Four) :
    2 * ricc h.M j i x - P i (gauge U j) x - P j (gauge U i) x +
      box4 (current U x) (ge h.M i j) x - source i j (datum U x) = 0 := by
  refine Eq.trans ?_ (principal_trace hx (h.smooth hx) i j)
  rw [ricc,trace_ricci hx,h.gauge_partial hx,h.gauge_partial hx,source,box4]
  simp only [h.rm_value hx,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h.inv_eq,show (datum U x).1 = current U x from rfl,principal]
  ring

end Reduced

end Einstein
end Vacuum.Repair
