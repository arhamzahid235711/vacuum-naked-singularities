module

public import Vacuum.Repair.WaveOperator

/-!
# The exact second-order Cauchy equations on a cylinder
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R : ℝ} {p : Space} {z : Event}
    {H : Band Q r} {Y : Column (Node ι)}

def Model.equation (Q : Model ι) (U : Column ι) (z : Event) : Prop :=
  ∀ i, wave (Q.B (evaluate U z)) (Q.C (evaluate U z)) (U i) z = Q.F i (arguments U z)

structure Solution (Q : Model ι) (T : ℝ) (p : Space) (R : ℝ) (U : Column ι) : Prop where
  regular : ∀ i, Regular T p R (U i)
  equation : ∀ z ∈ cyl T p R, Q.equation U z
  symbol : ∀ z ∈ cyl T p R,
    Admissible (Q.C (evaluate U z)) ∧ Signal 2 (block (Q.B (evaluate U z)) (Q.C (evaluate U z)))
  smooth_B : ∀ k, Regular T p R (fun z => Q.B (evaluate U z) k)
  smooth_C : ∀ k l, Regular T p R (fun z => Q.C (evaluate U z) k l)

lemma td_congr {F G : Spacetime} (h : F =ᶠ[𝓝 z] G) : td F z = td G z := by
  have he : (fun s => F (s,z.2)) =ᶠ[𝓝 z.1] (fun s => G (s,z.2)) :=
    h.comp_tendsto (show Tendsto (fun s => (s,z.2)) (𝓝 z.1) (𝓝 z) from
      (continuous_id.prodMk continuous_const).continuousAt)
  exact he.deriv_eq

namespace Development
variable (h : Solves H.law T p R Y) (hi : Aligned Q p R Y)
include h hi

theorem equation (hz : z ∈ cyl T p R) : Q.equation (field Y) z := by
  intro i
  have hv : td (field Y i) =ᶠ[𝓝 z] rate Y i := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact field_deriv h hy i
  rw [wave,td_congr hv,rate_deriv h hz,recovered_inputs h hi hz,← beam_principal h hi hz,drift]
  simp_rw [fun k => sd_congr k hv]
  ring

theorem solution : Solution Q T p R (field Y) := by
  refine ⟨fun i => h.regular (i,fieldSlot),fun _ hz => equation h hi hz,fun z hz => ?_,
    fun k z hz => ?_,fun k l z hz => ?_⟩
  · exact ⟨(H.valid _ (h.ball z hz)).positive,(H.valid _ (h.ball z hz)).signal⟩
  · exact ((H.valid _ (h.ball z hz)).shift k).comp (f:=evaluate (field Y)) z
      (smooth_evaluate (fun i => h.regular _ z hz))
  exact ((H.valid _ (h.ball z hz)).spatial k l).comp (f:=evaluate (field Y)) z
      (smooth_evaluate (fun i => h.regular _ z hz))

end Development

end Hyper
end Vacuum.Repair
