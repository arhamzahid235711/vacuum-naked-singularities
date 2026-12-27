module

public import Vacuum.Repair.VariableExistence

/-!
# Global smooth extension of the symmetric evolution by compact spatial cutoffs
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {m : ℕ} {R S : ℝ} {U : Wave.Field ι}
    {Q : Quasi ι} {P : Base ι → Prop}

def restrictTest (P : Base ι → Prop) (R : ℝ) (w : Base ι) : Prop :=
  ‖w.1.2‖ ≤ R → P w

def scalarCut (R : ℝ) (f : Base ι → ℝ) (w : Base ι) := gate R w.1.2 * f w

omit [Fintype ι] in
lemma scalarCut_in {w : Base ι} (hr : 0 < R) (hx : ‖w.1.2‖ ≤ R) (f : Base ι → ℝ) :
    scalarCut R f w = f w := by rw [scalarCut,gate_inside hr hx,one_mul]

omit [Fintype ι] in
lemma scalarCut_out {w : Base ι} (hr : 0 < R) (hx : 5/4*R < ‖w.1.2‖) (f : Base ι → ℝ) :
    scalarCut R f w = 0 := by rw [scalarCut,gate_outside hr hx.le,zero_mul]

lemma scalarCut_zero {w : Base ι} (hr : 0 < R) (hx : 5/4*R < ‖w.1.2‖) (f : Base ι → ℝ) :
    ContDiffAt ℝ ∞ (scalarCut R f) w := by
  apply (show ContDiffAt ℝ ∞ (fun _ : Base ι => (0:ℝ)) w from contDiffAt_const).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.snd.norm.continuousAt (x:=w)).eventually
    (lt_mem_nhds hx)] with y hy
  exact scalarCut_out hr hy f

lemma scalarCut_reg {w : Base ι} {f : Base ι → ℝ} (h : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (scalarCut R f) w :=
  ((gate_smooth R).contDiffAt.comp (f:=fun y : Base ι => y.1.2) w contDiffAt_fst.snd).mul h

namespace Quasi

def truncated (Q : Quasi ι) (R : ℝ) : Quasi ι :=
  ⟨fun k i j => scalarCut R (Q.A k i j),fun i => scalarCut R (Q.F i)⟩

lemma regular.truncated {p : Event} (h : Q.regular p) (R : ℝ) : (Q.truncated R).regular p := by
  refine ⟨h.1.mono fun w hw => ⟨fun k i j => ⟨scalarCut_reg (hw.1 k i j).1,?_⟩,
    fun i => scalarCut_reg (hw.2 i)⟩,h.2.mono fun z hz i => ?_⟩
  · exact congrArg (gate R w.1.2 * ·) (hw.1 k i j).2
  simp [Quasi.truncated,scalarCut,hz]

lemma truncated_exterior (Q : Quasi ι) (P : Base ι → Prop) (hr : 0 < R) :
    (Q.truncated R).Exterior (restrictTest P R) (5/4*R) := by
  refine ⟨fun w hw => ⟨fun k i j => ⟨scalarCut_zero hr hw _,?_⟩,
    fun i => scalarCut_zero hr hw _⟩,fun w hw _ _ _ => scalarCut_out hr hw _,
    fun w hw i => scalarCut_out hr hw _,fun w hw hx => ?_⟩
  · exact (scalarCut_out hr hw _).trans (scalarCut_out hr hw _).symm
  exact False.elim (by linarith)

theorem localize (hr : 0 < R)
    (h : ∀ p ∈ boxSet S (2*R), Q.regular p)
    (hp : ∀ p ∈ boxSet S (2*R), ∀ᶠ w in 𝓝 (p,(0 : State ι)), P w) :
    (Q.truncated R).Localized (restrictTest P R) S (5/4*R) := by
  have he := truncated_exterior Q P hr
  refine ⟨he,fun p hx => ?_,fun p hx => ?_⟩
  · rcases le_or_gt ‖p.2‖ (2*R) with hh|hh
    · exact (h p (box_mem.mpr ⟨(box_mem.mp hx).1,hh⟩)).truncated R
    have hh' : 5/4*R < ‖p.2‖ := by linarith
    refine ⟨?_,?_⟩
    · filter_upwards [(continuous_fst.snd.norm.continuousAt (x:=(p,(0 : State ι)))).eventually
        (lt_mem_nhds hh')] with w hw
      exact he.smooth w hw
    filter_upwards [(continuous_snd.norm.continuousAt (x:=p)).eventually (lt_mem_nhds hh')]
      with z hz
    exact he.F (z,0) hz
  rcases le_or_gt ‖p.2‖ (2*R) with hh|hh
  · exact (hp p (box_mem.mpr ⟨(box_mem.mp hx).1,hh⟩)).mono fun _ hw _ => hw
  have hh' : 5/4*R < ‖p.2‖ := by linarith
  filter_upwards [(continuous_fst.snd.norm.continuousAt (x:=(p,(0 : State ι)))).eventually
    (lt_mem_nhds hh')] with w hw
  exact he.stable w hw

lemma rhs_in {z : Event} (hr : 0 < R) (hx : ‖z.2‖ ≤ R)
    (Q : Quasi ι) (U : Wave.Field ι) (i : ι) :
    (Q.truncated R).rhs z U i z.2 = Q.rhs z U i z.2 := by
  simp [rhs,truncated,scalarCut,gate_inside hr hx]

end Quasi
end LocalWave
end Vacuum.Repair

