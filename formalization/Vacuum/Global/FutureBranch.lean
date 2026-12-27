module

public import Vacuum.Global.FanVariation

/-!
# Future branch of signed geodesic separation

The level is set to zero off the future timelike branch. Continuity
across the cone follows by squeeze, and the C³ level and its exact
differential are used only at points with positive value.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Variation
open Geometry

def test (M : Lorentz) (T v : Vec → Vec) (x : Vec) := M.g x (T x) (v x)

def branch (M : Lorentz) (T v : Vec → Vec) (x : Vec) :=
  if test M T v x < 0 then max (separation M v x) 0 else 0

variable {M : Lorentz} {T v : Vec → Vec} {x : Vec}

theorem branch_positive :
    0 < branch M T v x ↔ FutureTimelike (M.g x) (T x) (v x) := by
  unfold branch test separation FutureTimelike
  split <;> simp_all

theorem branch_bound (M : Lorentz) (T v : Vec → Vec) (x : Vec) :
    0 ≤ branch M T v x ∧ branch M T v x ≤ max (separation M v x) 0 := by
  unfold branch
  split <;> simp

theorem test_cont (h : Oriented M T) (hx : x ∈ M.domain) (hv : ContinuousAt v x) :
    ContinuousAt (test M T v) x :=
  ((M.g_diff hx).continuousAt.clm_apply
    (h.cont.continuousAt (M.isOpen.mem_nhds hx))).clm_apply hv

theorem separation_cont (hx : x ∈ M.domain) (hv : ContinuousAt v x) :
    ContinuousAt (separation M v) x :=
  (((M.g_diff hx).continuousAt.clm_apply hv).clm_apply hv).neg

theorem branch_germ (h : Oriented M T) (hx : x ∈ M.domain) (hv : ContinuousAt v x)
    (hp : 0 < branch M T v x) :
    branch M T v =ᶠ[𝓝 x] separation M v := by
  have ht : test M T v x < 0 := (branch_positive.mp hp).2
  have hs : 0 < separation M v x := neg_pos.mpr (branch_positive.mp hp).1
  filter_upwards [(test_cont h hx hv).eventually (eventually_lt_nhds ht),
    (separation_cont hx hv).eventually (eventually_gt_nhds hs)] with y hy hy'
  simp [branch,hy,max_eq_left hy'.le]

theorem branch_cont (h : Oriented M T) (hx : x ∈ M.domain) (hv : ContinuousAt v x) :
    ContinuousAt (branch M T v) x := by
  have hc := separation_cont hx hv
  rcases le_or_gt (separation M v x) 0 with hs | hs
  · have h₀ : max (separation M v x) 0 = 0 := max_eq_right hs
    have h₁ : branch M T v x = 0 := le_antisymm
      ((branch_bound M T v x).2.trans h₀.le) (branch_bound M T v x).1
    have ht : Tendsto (fun y => max (separation M v y) 0) (𝓝 x) (𝓝 0) := by
      have hm : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
      simpa only [Function.comp_def,h₀] using (hm.continuousAt.comp hc).tendsto
    unfold ContinuousAt
    rw [h₁]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => (branch_bound _ _ _ _).1) (fun _ => (branch_bound _ _ _ _).2)
  have hne : test M T v x ≠ 0 := (lorentz_signature M hx).time_pair_ne (h.time _ hx)
    (neg_pos.mp hs)
  rcases lt_or_gt_of_ne hne with ht | ht
  · have hp : 0 < branch M T v x := branch_positive.mpr
      (show FutureTimelike (M.g x) (T x) (v x) from ⟨neg_pos.mp hs,ht⟩)
    exact hc.congr_of_eventuallyEq (branch_germ h hx hv hp)
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(test_cont h hx hv).eventually (eventually_gt_nhds ht)] with y hy
  exact ite_eq_right (not_lt.mpr hy.le)

end Vacuum.Global.Variation
