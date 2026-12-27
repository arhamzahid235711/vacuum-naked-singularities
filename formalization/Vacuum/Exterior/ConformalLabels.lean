module

public import Vacuum.Exterior.TransitionJets

/-!
Recovery of the transition in the prescribed curl problem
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

namespace Conformal
abbrev Data (J : Options O) (C : ℝ) := Sample J .conformal C

theorem input (a : Data J C) :
    ∃ A, A.valid J.K ∧ Instability.Change a.I.trace A a.F J.K (C*a.ε) ∧ J.S.byCurl A a.e :=
  a.input.2.2

def chart (a : Data J C) := (input a).choose

theorem facts (a : Data J C) :
    (chart a).valid J.K ∧ Instability.Change a.I.trace (chart a) a.F J.K (C*a.ε) ∧
    J.S.byCurl (chart a) a.e := (input a).choose_spec

def ι (j : Bool) (a : Data J C) (y : Label) := (a.F (skyChart (pole j) y)).val
def proj (v : Vec) : Label := ![2*v 1/(1+v 3),2*v 2/(1+v 3)]
def φ (a : Data J C) := transition a.F north north

theorem coords (ξ : Sky) : proj ξ.val = unchart north ξ := by
  rw [unchart,north_id]
  rfl

theorem smooth (y : Label) : ContDiffAt ℝ 2 proj (north.sky y) := by
  have he : 0 < 1 + north.sky y 3 := by
    have hh : 0 < Frame.D north (skyChart north y) := Frame.mem _ _
    rw [Frame.D,north_id] at hh
    exact hh
  rw [contDiffAt_pi]
  intro k
  fin_cases k <;> simp [proj] <;> fun_prop (disch := exact he.ne')

variable {l : Filter (Data J C)} (z : Cluster l)
include z

theorem embedded (j : Bool) {y : Label} (hy : y ∈ disk) :
    Second l y (ι j) (pole j).sky := by
  have hm : Tendsto (fun d => C*d.ε) l (𝓝 0) := by simpa using z.small.const_mul C
  refine Second.bound (Frame.regular _ _).contDiffAt hm ?_
  apply Eventually.of_forall
  intro d
  have h := (facts d).2.1.forward j y hy
  have hk : 2 ≤ J.K := by have := reserve J;omega
  exact ⟨h.1.of_le (by exact_mod_cast hk),fun k hk' => h.2 k (hk'.trans hk)⟩

theorem north_jet (y : Label) : Second l y (ι true) north.sky := by
  by_cases hy : y ∈ disk
  · exact embedded z true hy
  rw [disk,Metric.mem_closedBall,dist_zero_right,not_le] at hy
  have h : y ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ((embedded z false (disk_image hy.le)).pre (inversion_smooth h _)).congr ?_ ?_
  · refine Eventually.of_forall fun d => ?_
    filter_upwards [eventually_ne_nhds h] with x hx
    exact congrArg (fun ξ => (d.F ξ).val) (two_poles hx)
  filter_upwards [eventually_ne_nhds h] with x hx
  exact congrArg Subtype.val (two_poles hx)

theorem transition_jet (x : Label) : Second l x φ id := by
  refine ((north_jet z x).compose (smooth x)).congr ?_ ?_
  · exact Eventually.of_forall fun d => Eventually.of_forall fun y =>
      (coords (d.F (skyChart north y))).symm
  exact Eventually.of_forall fun y => ((coords (skyChart north y)).trans
    (Frame.unchart_sky north y)).symm

theorem seen (x : Label) :
    ∀ᶠ a in l, ∀ᶠ y in 𝓝 x, a.F (skyChart north y) ∈ Frame.domain north := by
  have ht : Tendsto (fun a => 1+ι true a x 3) l (𝓝 (1+north.sky x 3)) :=
    ((tendsto_pi_nhds.mp (north_jet z x).val) 3).const_add _
  have hp : 0 < 1+north.sky x 3 := by
    have hh : 0 < Frame.D north (skyChart north x) := Frame.mem _ _
    rw [Frame.D,north_id] at hh
    exact hh
  filter_upwards [ht.eventually_const_lt hp,(north_jet z x).there] with a ha hd
  have hc : ContinuousAt (fun y => 1+ι true a y 3) x :=
    continuousAt_const.add (continuousAt_pi.mp hd.continuousAt _)
  filter_upwards [hc.eventually (lt_mem_nhds ha)] with y hy
  change 0 < Frame.D _ _
  rw [Frame.D,north_id]
  exact hy

omit z in
theorem mat_id : Change.mat (ContinuousLinearMap.id ℝ Label) = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Change.mat_apply,Angular.e,FlatCone.basis]

def matrix (a : Data J C) (y : Label) := Change.mat (fderiv ℝ (φ a) y)

theorem jet_matrix (x : Label) :
    First l (fun _ => x) x matrix (fun _ => 1) := by
  refine ((transition_jet z x).der.comp Change.mat.contDiff.contDiffAt).congr ?_ ?_
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
  exact Eventually.of_forall fun y => by simp [mat_id]

omit z in
theorem det_cont : Continuous (fun g : Screen => g.det) := by
  have hc (i j : Fin 2) : Continuous (fun g : Screen => g i j) := (Sheet.entry i j).continuous
  simp only [Matrix.det_fin_two]
  exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))

theorem nonsingular (x : Label) :
    ∀ᶠ a in l, ∀ᶠ y in 𝓝 x, (matrix a y).det ≠ 0 := by
  have ht := det_cont.continuousAt.tendsto.comp (jet_matrix z x).val
  filter_upwards [ht.eventually (eventually_ne_nhds (show (1:Screen).det ≠ 0 by simp)),(jet_matrix z x).there] with a h hd
  exact (det_cont.continuousAt.comp hd.continuousAt).eventually (eventually_ne_nhds h)


open scoped Matrix

omit z in
theorem multiply (L : Label →L[ℝ] Label) (v : Label) : v ᵥ* Change.mat L = L v := by
  conv_rhs => rw [Change.expand v,map_sum]
  ext k
  rw [Matrix.vecMul,dotProduct,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul];rfl

omit z in
theorem smooth_vec : ContDiff ℝ 1 (fun p : Label × Screen => p.1 ᵥ* p.2) := by
  rw [contDiff_pi]
  intro j
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  have h (k : Fin 2) : ContDiff ℝ 1 (fun p : Label × Screen => p.1 k * p.2 k j) :=
    (by fun_prop : ContDiff ℝ 1 (fun p : Label × Screen => p.1 k)).mul
       ((Sheet.entry k j).contDiff.comp contDiff_snd)
  exact (h 0).add (h 1)

def U (d : Data J C) := d.ε⁻¹ • (chart d).b north

theorem returned (x : Label) : ∀ᶠ d in l,
    U d =ᶠ[𝓝 x] fun y => d.B true (φ d y) ᵥ* (matrix d y)⁻¹ := by
  filter_upwards [seen z x,nonsingular z x] with d hd hh
  filter_upwards [hd,hh] with y hy hs
  have he : fderiv ℝ (φ d) y ((chart d).b north y) =
      d.I.trace.b north (φ d y) := ((facts d).2.1.chart north north y _
      (Frame.sky_unchart hy).symm).2.1
  have hb : U d y ᵥ* matrix d y = d.B true (φ d y) := by
    rw [matrix,multiply,U,Pi.smul_apply,map_smul,he]
    rfl
  rw [← hb,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hs),Matrix.vecMul_one]

theorem jets [l.NeBot] (x : Label) : First l (fun _ => x) x U (z.B true) := by
  have hp := (transition_jet z x).first
  have hq := (z.jets_B true hp.val).chain hp
  have hj := (jet_matrix z x).inv (by simp)
  refine ((hq.prod hj).comp smooth_vec.contDiffAt).congr (returned z x) ?_
  exact Eventually.of_forall fun _ => by simp

end Conformal
end Sample
end Latitude
end Vacuum.Exterior
