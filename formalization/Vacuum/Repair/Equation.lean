module

public import Vacuum.Repair.Profile

/-!
# Consistency in physical space and exact identification of the limiting equation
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

namespace Launch
variable (H : Launch L m R T U)

include H

theorem derivative_tends (ht : |t| ≤ T) (i : ι) (k : Index) (x : Space) :
    Tendsto (fun n => L.delta R U k i ((ofTime t).locate n ht) x) (refining : Filter ℕ)
      (𝓝 (diff k (L.profile R T U t i) x)) := by
  obtain ⟨C,hC,hb⟩ := (H.sample_steady i).space_lip [k]
  have he : Tendsto (fun n => L.delta R U k i ((ofTime t).locate n ht) x -
      diff k (L.state R U ((ofTime t).locate n ht) i) x) (refining : Filter ℕ) (𝓝 0) := by
    have hh : Tendsto (fun n => C*pitch n) (refining : Filter ℕ) (𝓝 0) := by
      simpa using pitch_tends.const_mul C
    apply squeeze_zero_norm _ hh
    intro n
    let q := (ofTime t).locate n ht
    rw [Real.norm_eq_abs]
    exact central_error (i := k) ((H.sampled i q).differentiable (by simp))
      (hb q) hC (pitch_pos n) x
  have hd : Tendsto (fun n => diff k (L.state R U ((ofTime t).locate n ht) i) x)
      (refining : Filter ℕ) (𝓝 (diff k (L.profile R T U t i) x)) := H.profile_tends ht i [k] x
  simpa only [sub_add_cancel,zero_add] using he.add hd

lemma coefficient_tends (ht : |t| ≤ T) {f : State ι → ℝ} (h : Coeff r f) (x : Space) :
    Tendsto (fun n => f (atPoint (L.state R U ((ofTime t).locate n ht)) x))
      (refining : Filter ℕ) (𝓝 (f (atPoint (L.profile R T U t) x))) :=
  (h.smooth _ (H.profile_range ht x)).continuousAt.tendsto.comp (H.state_tends ht x)

theorem velocity_eq (ht : |t| ≤ T) :
    L.velocity R T U t = L.equation R (L.profile R T U t) := by
  funext i x
  apply tendsto_nhds_unique ((H.slope_steady i []).extract_tends ht x)
  have hB := (H.coefficient_tends ht (L.regularB i) x).const_mul (gate (R/2) x)
  have hA (j : ι) (k : Index) :=
    ((H.coefficient_tends ht (L.regularA k i j) x).const_mul (gate (R/2) x)).mul
       (H.derivative_tends ht j k x)
  exact (tendsto_finsetSum Finset.univ (fun j _ => tendsto_finsetSum Finset.univ
    (fun k _ => hA j k))).add hB

theorem solves (i : ι) (w : Word) {z : Event} (hz : z ∈ slab T) :
    HasFDerivAt (fun u : Event => jet w (L.profile R T U u.1 i) u.2)
      (combine (jet w (L.equation R (L.profile R T U z.1) i) z.2)
        (fun k => jet (k::w) (L.profile R T U z.1 i) z.2)) z := by
  have hh := H.velocity_derivative i w hz
  rwa [H.velocity_eq (show |z.1| < T from hz).le] at hh

end Launch

end Wave
end Vacuum.Repair
