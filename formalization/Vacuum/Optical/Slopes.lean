module

public import Vacuum.Optical.Jet
public import Vacuum.Geometry.ShearEnergy
public import Vacuum.Geometry.Launch
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positive area slopes

A regular vacuum congruence off one exceptional parameter controls the
sign on both intervals. Continuity of the first jet bridges the parameter.
Neither a classical curvature trace at the cut nor a bound on the
curvature there is used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry

theorem decreasing_across {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Ioi 0))
    (hd : ∀ s, 0 < s → s ≠ c → DifferentiableAt ℝ f s ∧ deriv f s ≤ 0) :
    AntitoneOn f (Ioi 0) := by
  have slab (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (h : c ∉ Ioo a b) :
      f b ≤ f a := by
    have hlocal (s) (hs : s ∈ interior (Icc a b)) :
        DifferentiableAt ℝ f s ∧ deriv f s ≤ 0 := by
      rw [interior_Icc] at hs
      exact hd s (lt_trans ha hs.1) (fun he => h (he ▸ hs))
    have hh := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hc.mono (fun _ h' => lt_of_lt_of_le ha h'.1))
      (fun s hs => (hlocal s hs).1.differentiableWithinAt) (fun s hs => (hlocal s hs).2)
    exact hh (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro a ha b _ hab
  by_cases h : c ∈ Ioo a b
  · exact (slab c b (lt_trans ha h.1) h.2.le (by simp)).trans (slab a c ha h.1.le (by simp))
  · exact slab a b ha hab h

namespace Ray
variable {q : Ray} {c s : ℝ}

/-- Local realization of an affinely marked cut in a vacuum chart.
Here Pars is the affine and angular parameter chart on the null sheet. -/
def VacuumAt (q : Ray) (s : ℝ) :=
  ∃ (M : Lorentz) (σ : Pars → Vec) (k : Pars)
    (a : Fin 2 → Pars) (r : ℝ → Pars),
    M.IsVacuum ∧ (∀ᶠ t in 𝓝 s, HasDerivAt r k t) ∧
    (∀ᶠ t in 𝓝 s, M.CutAt σ k a (r t)) ∧ q.G =ᶠ[𝓝 s] M.cut σ a ∘ r

theorem vacuum_of_launch {M : Lorentz} (L : Launch M) (hv : M.IsVacuum)
    (hs : s ∈ Ioo 0 L.T) {y : Label} (hy : y ∈ L.U) {a : Fin 2 → Label}
    (hp : 0 < (L.metric a y s).det) (hg : q.G =ᶠ[𝓝 s] L.metric a y) :
    q.VacuumAt s :=
  ⟨M,L.σ,radial,angular ∘ a,ray y,hv,Eventually.of_forall (ray_deriv y),
    L.cut_near hs hy hp,hg⟩

theorem VacuumAt.decrease (h : q.VacuumAt s) :
    DifferentiableAt ℝ (deriv (area ∘ q.G)) s ∧ deriv (deriv (area ∘ q.G)) s ≤ 0 := by
  obtain ⟨M,σ,k,a,r,hv,hr,hc,he⟩ := h
  have hh : area ∘ q.G =ᶠ[𝓝 s] area ∘ (M.cut σ a ∘ r) := he.fun_comp area
  obtain ⟨_,_,_,_,hdd,_⟩ := M.vacuum_optics hv hr hc
  rw [hh.deriv.deriv_eq]
  exact ⟨(hdd.congr_of_eventuallyEq hh.deriv).differentiableAt,(M.vacuum_concavity hv hr hc).1⟩


theorem Regular.slopeAtTop (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1)) :
    Tendsto (deriv (area ∘ q.G)) atTop (𝓝 (q.F 1)) := by
  have ht : Tendsto compact atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_compact,?_⟩
    filter_upwards [eventually_gt_atTop 0] with s hs using Ioo_subset_Icc_self (compact_mem hs)
  have h1 : CutJet.speed (q.jet 1) = q.F 1 := by simp [CutJet.speed,jet]
  rw [← h1]
  refine ((CutJet.speed_cont.comp_continuousOn cj 1 (by simp)).tendsto.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs using (h.area_deriv hs).deriv.symm

theorem Regular.lower_slope (h : q.Regular) (cj : ContinuousOn q.jet (Icc 0 1))
    (hv : ∀ s, 0 < s → s ≠ c → q.VacuumAt s) (hs : 0 < s) :
    q.F 1 ≤ deriv (area ∘ q.G) s := by
  have hc : ContinuousOn (deriv (area ∘ q.G)) (Ioi 0) := by
    have hm : MapsTo compact (Ioi 0) (Icc 0 1) :=
      fun _ ht => Ioo_subset_Icc_self (compact_mem ht)
    have hco : ContinuousOn compact (Ioi 0) :=
      fun _ ht => (compact_deriv ht).continuousAt.continuousWithinAt
    exact ((CutJet.speed_cont.comp_continuousOn cj).comp hco hm).congr
      (fun _ ht => (h.area_deriv ht).deriv)
  have ha := decreasing_across hc (fun s hs hne => (hv s hs hne).decrease)
  apply le_of_tendsto (h.slopeAtTop cj)
  filter_upwards [eventually_ge_atTop s] with t ht using ha hs (lt_of_lt_of_le hs ht) ht

end Ray
end Vacuum.Optical
