module

public import Vacuum.Repair.TimeOrder

/-!
# Joint differentiability of nonlinear functions and of the full spatial operator
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {n : ℕ} {T R r : ℝ} {V : ℝ → Field ι}

def evalOn (V : ℝ → Field ι) (f : State ι → ℝ) : Fields ℝ :=
  fun t => f ∘ atPoint (V t)

structure InRange (R r : ℝ) (V : ℝ → Field ι) : Prop where
  slices : ∀ t, Slice R (V t)
  bound : ∀ t x, ‖atPoint (V t) x‖ ≤ r

def JointField (n : ℕ) (T : ℝ) (V : ℝ → Field ι) : Prop :=
  ∀ i, TimeOrder n T (fun t => V t i)

namespace InRange

lemma nice (h : InRange R r V) {f : State ι → ℝ} (hf : Coeff r f) : Nice (evalOn V f) :=
  fun t => hf.comp (h.slices t) (h.bound t)

lemma chain (h : InRange R r V) {f : State ι → ℝ} (hf : Coeff r f) (k : Index) :
    partJet [k] (evalOn V f) = fun t x => ∑ i,
      (evalOn V (componentD f i) * partJet [k] (fun t => V t i)) t x :=
  funext fun t => hf.chain (h.slices t) (h.bound t) k

lemma coeff_joint (h : InRange R r V) (hv : JointField n T V)
    {f : State ι → ℝ} (hf : Coeff r f) : Joint n T (evalOn V f) := by
  intro z hz
  have he : ContDiffAt ℝ n (fun y : Event => atPoint (V y.1) y.2) z :=
    contDiffAt_pi.mpr (fun i => (hv i).jets [] z hz)
  exact (contDiffAt_infty.mp (hf.smooth _ (h.bound z.1 z.2)) n).comp z he

lemma coeff_jet (h : InRange R r V) (hv : JointField n T V)
    {f : State ι → ℝ} (hf : Coeff r f) (w : Word) : Joint n T (partJet w (evalOn V f)) := by
  cases w using List.reverseRecOn with
  | nil => exact h.coeff_joint hv hf
  | append_singleton w k =>
    rw [partJet_append,h.chain hf]
    apply Joint.jet_sum Finset.univ
      (fun i => evalOn V (componentD f i) * partJet [k] (fun t => V t i))
      (fun i _ => (h.nice (hf.derivative i)).mul ((hv i).slices.jet [k]))
    intro i _
    apply Joint.jet_product (h.nice (hf.derivative i)) ((hv i).slices.jet [k])
    intro u v he
    rw [← partJet_append]
    exact (coeff_jet h hv (hf.derivative i) u).mul ((hv i).jets (v++[k]))
termination_by w.length
decreasing_by subst_vars; simp_all only [List.length_append,List.length_singleton];omega

lemma coeff (h : InRange R r V) (hv : JointField n T V)
    {f : State ι → ℝ} (hf : Coeff r f) : TimeOrder n T (evalOn V f) :=
  ⟨h.nice hf,h.coeff_jet hv hf⟩

theorem equation (h : InRange R r V) (hv : JointField n T V) (L : Law ι r) :
    JointField n T (fun t => L.equation R (V t)) := by
  intro i
  have hg : TimeOrder n T (fun _ => gate (R/2)) := TimeOrder.fixed (gate_smooth _)
  exact (TimeOrder.sum Finset.univ
    (fun j t x => ∑ k, ((fun _ => gate (R/2)) * evalOn V (L.A k i j) *
      partJet [k] (fun t => V t j) : Fields ℝ) t x)
    (fun j _ => TimeOrder.sum Finset.univ
      (fun k => (fun _ => gate (R/2)) * evalOn V (L.A k i j) * partJet [k] (fun t => V t j))
      (fun k _ => (hg.mul (h.coeff hv (L.regularA k i j))).mul ((hv j).derivative k)))).add
    (hg.mul (h.coeff hv (L.regularB i)))

end InRange

end Wave
end Vacuum.Repair
