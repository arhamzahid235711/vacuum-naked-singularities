module

public import Vacuum.Repair.JetLevels

/-!
# Mixed derivatives as smooth functions on successively enlarged state balls
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r T R : ℝ} {p : Space} {z : Event}
    {U : Column ι} {f : State ι → ℝ} {L : Law ι r}

def Law.ordinary (L : Law ι r) (d : Axis) (i : ι) (u : State (Layer ι)) : ℝ :=
  match d with
  | none => (∑ j, ∑ k, up (L.A k i j) u * u (some k,j)) + up (L.B i) u
  | some k => u (some k,i)

def Law.chainRule (L : Law ι r) (d : Axis) (f : State ι → ℝ) (u : State (Layer ι)) :=
  ∑ i, up (componentD f i) u * L.ordinary d i u

lemma Law.ordinary_regular (L : Law ι r) (d : Axis) (i : ι) :
    Coeff r (L.ordinary d i) := by
  cases d with
  | some k => exact Coeff.read r (some k,i)
  | none =>
    exact (Coeff.sum (fun j u => ∑ k, up (L.A k i j) u * u (some k,j)) fun j =>
      Coeff.sum (fun k => up (L.A k i j) * Wave.read (some k,j)) fun k =>
        (L.regularA k i j).up.mul (Coeff.read ..)).add (L.regularB i).up

lemma Law.chain_regular (L : Law ι r) (hf : Coeff r f) (d : Axis) :
    Coeff r (L.chainRule d f) :=
  Coeff.sum (fun i => up (componentD f i) * L.ordinary d i)
    (fun i => (hf.derivative i).up.mul (L.ordinary_regular d i))

lemma Solves.ordinary (h : Solves L T p R U) (hz : z ∈ cyl T p R) (d : Axis) (i : ι) :
    del d (U i) z = L.ordinary d i (evaluate (enrich U) z) := by
  cases d with
  | some k => exact del_space (h.regular i z hz) k
  | none =>
    rw [del_time (h.regular i z hz)]
    exact h.law _ hz i

lemma Solves.chain (h : Solves L T p R U) (hz : z ∈ cyl T p R) (hf : Coeff r f) (d : Axis) :
    del d (f ∘ evaluate U) z = L.chainRule d f (evaluate (enrich U) z) := by
  rw [hf.del_eq (fun i => h.regular i z hz) (h.ball _ hz) d]
  simp_rw [h.ordinary hz d]
  rfl

lemma iter_append (v w : List Axis) (F : Spacetime) : iter (v++w) F = iter v (iter w F) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append,iter,ih]

lemma iter_congr {F G : Spacetime} (w : List Axis) (h : F =ᶠ[𝓝 z] G) :
    iter w F z = iter w G z := by
  induction w generalizing z with
  | nil => exact h.eq_of_nhds
  | cons i w ih =>
    exact del_congr i (h.eventually_nhds.mono (fun _ hy => ih hy))

lemma iter_smooth {F : Spacetime} (h : SmoothAt F z) (w : List Axis) :
    SmoothAt (iter w F) z := by
  induction w with
  | nil => exact h
  | cons i w ih => exact del_smooth ih i

lemma Solves.iter_chain (h : Solves L T p R U) (hz : z ∈ cyl T p R) (hf : Coeff r f)
    (w : List Axis) (d : Axis) :
    iter (w++[d]) (f ∘ evaluate U) z =
      iter w (L.chainRule d f ∘ evaluate (enrich U)) z := by
  rw [iter_append]
  apply iter_congr
  filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
  exact h.chain hy hf d


end Wave
end Vacuum.Repair
