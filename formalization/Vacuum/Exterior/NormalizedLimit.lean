module

public import Vacuum.Exterior.NormalizedCut

/-!
One joint limit for all labels at vanishing twist amplitude
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Sample
open Latitude.Slice Incoming
variable {O : Orders} {J : Options O} {i : Prescription} {C : ℝ}

structure Cluster (l : Filter (Sample J i C)) where
  height : Tendsto e l (𝓝[>] 0)
  k : ℝ
  H : Bool → Angular.Two
  B : Bool → Angular.One
  lapse : Tendsto Sample.k l (𝓝 k)
  metric : ∀ j y, Tendsto (fun a => a.H j y) l (𝓝 (H j y))
  shift : ∀ j y, Tendsto (fun a => a.B j y) l (𝓝 (B j y))

theorem cluster {u : Ultrafilter (Sample J i C)} (h : Tendsto e u.toFilter (𝓝[>] 0)) :
    Nonempty (Cluster u.toFilter) := by
  choose H hH using fun j => extract (control_H u.toFilter j)
  choose B hB using fun j => extract (control_B u.toFilter j)
  obtain ⟨k,_,hk⟩ := ultralimit (u := u) (f := Sample.k) (isCompact_Icc (a := -C) (b := C))
    (Eventually.of_forall fun a => abs_le.mp a.basic.2)
  exact ⟨⟨h,k,H,B,hk,hH,hB⟩⟩

/-- This uniformity principle also allows the cut, prescription map and
test point to vary with amplitude. -/
theorem uniform {P : Sample J i C → Prop}
    (h : ∀ (u : Ultrafilter (Sample J i C)), Cluster u.toFilter →
      ∀ᶠ a in u.toFilter, P a) :
    ∀ᶠ a in comap e (𝓝[>] (0:ℝ)), P a := by
  by_contra hn
  have hf : ∃ᶠ a in comap e (𝓝[>] (0:ℝ)), ¬ P a := not_eventually.mp hn
  have hv := frequently_iff_neBot.mp hf
  let l := comap e (𝓝[>] (0:ℝ)) ⊓ 𝓟 {a | ¬P a}
  let u := Ultrafilter.of l
  have hu : u.toFilter ≤ l := Ultrafilter.of_le _
  have ht : Tendsto e u.toFilter (𝓝[>] 0) := tendsto_comap.mono_left (hu.trans inf_le_left)
  obtain ⟨z⟩ := cluster ht
  have hb : ∀ᶠ a in u.toFilter, ¬P a := le_principal_iff.mp (hu.trans inf_le_right)
  obtain ⟨a,ha,ha'⟩ := ((h u z).and hb).exists
  exact ha' ha

variable {l : Filter (Sample J i C)}

namespace Cluster
variable (z : Cluster l)
include z

theorem small : Tendsto ε l (𝓝 0) := by
  simpa using! (z.height.mono_right nhdsWithin_le_nhds).const_mul J.S.d

theorem scalar : ∀ᶠ a in l, ∀ o y,
    Front.scalarEquation (a.I.trace.g o) (a.I.trace.b o) a.I.κ y :=
  (z.height.eventually (supplied_scalar J C)).mono fun a h => h i a.I a.F a.input

theorem cut : ∀ᶠ a in l, a.I.trace.valid J.K := by
  filter_upwards [((z.small.const_mul C).eventually_lt_const
    (show C*(0:ℝ) < 1/72 by simp))] with a ha
  exact Frame.supplied_cut a.input ha.le

variable [l.NeBot] {a : Sample J i C → Label} {y : Label}

theorem smooth_H (j : Bool) : ContDiff ℝ 11 (z.H j) :=
  regular (n := 11) (control_H l j) (z.metric j)

theorem smooth_B (j : Bool) : ContDiff ℝ 11 (z.B j) :=
  regular (n := 11) (control_B l j) (z.shift j)

theorem jets_H (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => d.H j) (z.H j) :=
  First.measured (n := 10) (control_H l j) (z.metric j) ha

theorem jets_B (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => d.B j) (z.B j) :=
  First.measured (n := 10) (control_B l j) (z.shift j) ha


omit [l.NeBot] in
theorem metric_control (j : Bool) : control l (fun d => d.g j) 12 := by
  have hf := (control_H l j).1
  refine ⟨hf.mono fun d hd => ?_,?_⟩
  · change ContDiff ℝ 12 (d.g j)
    rw [d.metric]
    exact (round_smooth _).add (hd.const_smul d.ε)
  intro K hc
  obtain ⟨M,hM⟩ := Change.bounded (n := 12) hc (fun _ _ => (round_smooth _).contDiffAt)
  obtain ⟨N,hN⟩ := (control_H l j).2 K hc
  refine ⟨M+N,?_⟩
  filter_upwards [hf,hN,z.small.eventually_lt_const zero_lt_one] with d hd hn ht
  intro k hk x hx
  have hr : ContDiffAt ℝ k Instability.round x := (round_smooth _).contDiffAt
  have hv : ContDiffAt ℝ k (d.H j) x := hd.contDiffAt.of_le (by exact_mod_cast hk)
  have hw : ContDiffAt ℝ k (d.ε • d.H j) x := hv.const_smul d.ε
  rw [d.metric,iteratedFDeriv_add_apply hr hw,iteratedFDeriv_const_smul_apply hv]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg d.positive.le]
  exact add_le_add (hM.2 _ hk _ hx) ((mul_le_of_le_one_left (norm_nonneg _) ht.le).trans (hn _ hk _ hx))

omit [l.NeBot] in
theorem metric_limit (j : Bool) (y : Label) :
    Tendsto (fun d => d.g j y) l (𝓝 (Instability.round y)) := by
  have ht := (z.small.smul (z.metric j y)).const_add (Instability.round y)
  rw [zero_smul,add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun d => (congrFun (d.metric j) y).symm)

theorem jets_g (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => d.g j) Instability.round :=
  First.measured (n := 10) (z.metric_control j) (z.metric_limit j) ha

theorem lie (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    First l a y (fun d => Angular.lie (d.B j) (d.g j))
      (Angular.lie (z.B j) Instability.round) := by
  refine (z.jets_g j ha).lie (z.jets_B j ha)
    (First.gradient (n := 9) (z.metric_control j) (z.metric_limit j) ha)
    (First.gradient (n := 9) (control_B l j) (z.shift j) ha)
    ((round_smooth _).contDiffAt) ?_ ((z.smooth_B j).contDiffAt.of_le (by norm_num)) ?_
  · exact (z.metric_control j).1.mono fun d hd => hd.contDiffAt.of_le (by norm_num)
  exact (control_B l j).1.mono fun d hd => hd.contDiffAt.of_le (by norm_num)

end Cluster
end Sample
end Latitude
end Vacuum.Exterior
