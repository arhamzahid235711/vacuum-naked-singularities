module

public import Vacuum.Repair.GaugeInitial

/-!
# Finite-state formula prescribing the position and the full harmonic velocity
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

abbrev Block := Bool × Index × Index
abbrev Layer3 := State (Layer Block)
abbrev Starts := Wave.Field (Pairs Entry)
abbrev Samples := Wave.Field Block

def spatialBlock (u : Layer3) : Quads :=
  fun a => Fin.cases 0 (fun i => Fin.cases 0 (fun j => u (none,false,i,j)) a.2) a.1

def raised3 (i j : Index) (u : Layer3) := upper i.succ j.succ (spatialBlock u)

def christ3 (l i j : Index) (u : Layer3) :=
  (u (some i,false,l,j)+u (some j,false,l,i)-u (some l,false,i,j))/2

def rate00 (u : Layer3) :=
  2 * ∑ i : Index, ∑ j : Index, raised3 i j u * u (none,true,i,j)

def rate0i (l : Index) (u : Layer3) :=
  ∑ i : Index, ∑ j : Index, raised3 i j u * christ3 l i j u

def rateBlock (u : Layer3) : Quads :=
  fun a => Fin.cases (Fin.cases (rate00 u) (fun i => rate0i i u) a.2)
    (fun i => Fin.cases (rate0i i u) (fun j => -2 * u (none,true,i,j)) a.2) a.1

def prescribe (a : Pairs Entry) (u : Layer3) :=
  if a.1 then rateBlock u a.2 else spatialBlock u a.2

def start (W : Samples) : Starts := applyState prescribe (spatialLayer W)

lemma block_zero : spatialBlock 0 = 0 := by
  funext a
  rcases a with ⟨i,j⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

lemma block_smooth : ContDiff ℝ ∞ spatialBlock := by
  rw [contDiff_pi]
  rintro ⟨i,j⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    first | exact contDiff_const | exact contDiff_apply ℝ (fun _ => ℝ) (none,false,_,_)

lemma christ3_smooth (l i j : Index) : ContDiff ℝ ∞ (christ3 l i j) :=
  ((((contDiff_apply ℝ (fun _ : Layer Block => ℝ) (some i,false,l,j)).add
     (contDiff_apply ℝ (fun _ : Layer Block => ℝ) (some j,false,l,i))).sub
      (contDiff_apply ℝ (fun _ : Layer Block => ℝ) (some l,false,i,j))).div_const 2)

lemma prescribe_zero (a : Pairs Entry) : prescribe a 0 = 0 := by
  rcases a with ⟨_|_,i,j⟩
  · exact congrFun block_zero (i,j)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [prescribe,rateBlock,rate00,rate0i,christ3]

lemma smooth_prescribe : SmoothMap prescribe := by
  have ht : Tendsto spatialBlock (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [← block_zero]
    exact block_smooth.continuous.continuousAt
  refine ⟨prescribe_zero,?_⟩
  filter_upwards [ht.eventually signature_near] with u hu
  have hh (i j : Index) : ContDiffAt ℝ ∞ (raised3 i j) u :=
    (smooth_upper hu i.succ j.succ).comp u block_smooth.contDiffAt
  have h₀ : ContDiffAt ℝ ∞ rate00 u :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hh i j).mul (contDiff_apply ℝ (fun _ => ℝ) (none,true,i,j)).contDiffAt)
  have h₁ (l) : ContDiffAt ℝ ∞ (rate0i l) u :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hh i j).mul (christ3_smooth l i j).contDiffAt
  rintro ⟨_|_,i,j⟩
  · exact contDiffAt_pi.mp block_smooth.contDiffAt (i,j)
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact h₀
  · exact h₁ _
  · exact h₁ _
  exact contDiffAt_const.mul (contDiff_apply ℝ (fun _ : Layer Block => ℝ)
    (none,true,_,_)).contDiffAt

theorem start_control (m : ℕ) : ∃ r C, MapControl (m+1) m r C start := by
  obtain ⟨r,C,h⟩ := smooth_prescribe.control m
  exact ⟨_,_,(spatial_layer_control m one_pos).comp h⟩

end Einstein
end Vacuum.Repair
