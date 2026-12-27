module

public import Vacuum.Global.DiamondMetric
public import Vacuum.Global.Sky

/-!
# A nonempty vacuum slab and all-direction (NC)

The diamond is open at both compactified null boundaries. Q defines
the initial cone and Ω defines the future boundary. The slab proof
includes the vertex of the initial cone and the corners of the model.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem SingleChart.vacuum_of_metric {M : Geometry.Lorentz} {T : R4 → R4}
    (hT : Oriented M T) {U : Set R4} (hU : IsOpen U) (h : U.Nonempty)
    (hsub : U ⊆ M.domain) (hv : M.IsVacuum) :
    (SingleChart.ofMetric hT hU h hsub).atlas.IsVacuum := by
  let C := SingleChart.ofMetric hT hU h hsub
  intro i y hy b c
  have hy' : y ∈ C.U := by rw [← C.base_target i]; exact hy
  have hu : ChartIsometry (C.atlas.lorentz i) M C.D.T T id y := by
    refine chartIsometry_of_metric (C.atlas.lorentz_oriented i) hT hy (hsub hy') contDiffAt_id
      ?_ ?_
    · exact Eventually.of_forall fun _ _ _ => by simp; rfl
    simpa [C,SingleChart.ofMetric,orientedData] using hT.time _ (hsub hy')
  rw [← hu.ricci b c]
  exact hv _ (hsub hy') _ _

namespace Diamond
open Geometry
local notation "η" => Geometry.minkowski
local notation "e" => timeAxis

def U : Set Vec := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < Q x ∧ 0 < Ω x}

theorem U_open : IsOpen U := by
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const Q_cont).inter (isOpen_lt continuous_const Ω_cont)))

theorem U_nonempty : U.Nonempty := by
  refine ⟨![1/2,0,0,0],?_⟩
  norm_num [U,Ω,Q,minkowski_eq_mink,mink,timeAxis]

theorem U_subset : U ⊆ metric.domain := fun _ hx => hx.2.2.2

def chart : SingleChart := SingleChart.ofMetric oriented U_open U_nonempty U_subset

abbrev A : PhysicalAtlas U (U × Vec) Unit := chart.atlas

theorem atlas_vacuum : A.IsVacuum :=
  SingleChart.vacuum_of_metric oriented U_open U_nonempty U_subset vacuum

def K : Set Vec := {x | x ∈ closedBall 0 1 ∧ 0 ≤ x 0}

theorem K_compact : IsCompact K :=
  compact_sublevel (isCompact_closedBall 0 1) continuousOn_const
    (continuous_apply 0).continuousOn

theorem Q_norm {x : Vec} (hq : 0 ≤ Q x) (ht : 0 ≤ x 0) : ‖x‖ ≤ x 0 :=
  model_norm (neg_nonneg.mp hq) ht

theorem U_K : U ⊆ K := by
  intro x hx
  exact ⟨by simpa [mem_closedBall] using (Q_norm hx.2.2.1.le hx.1.le).trans hx.2.1.le,hx.1.le⟩

theorem physical {x : Vec} (hx : x ∈ K) (hΩ : 0 < Ω x) (hq : 0 < Q x) : x ∈ U := by
  have ht : 0 < x 0 := hx.2.lt_of_ne (by
    intro he
    have h := Q_le x
    rw [← he] at h
    nlinarith)
  have hb : x 0 ≤ 1 := by
    have hh : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx.1
    simpa [Real.norm_eq_abs,abs_of_nonneg hx.2] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hh 0
  have h₁ : x 0 < 1 := hb.lt_of_ne (by
    intro he
    have h : Ω x ≤ (1-x 0)^2 := Q_le (e-x)
    rw [he] at h
    linarith)
  exact ⟨ht,h₁,hq,hΩ⟩

def region : CompactRegion where
  K := K
  compact := K_compact
  D := orientedData Lorentz.flat time
  T := coord 0
  Ω := Ω
  m := Q
  levi := fun _ _ => (flat_oriented.regular (mem_univ _)).1
  time := fun _ _ => (coord 0).contDiff.contDiffAt
  factor := fun _ _ => Ω_regular _
  past := fun _ _ => Q_regular _
  temporal := by
    intro x hx v hv
    have h : η e v < 0 := hv.2
    rw [eta_time] at h
    rw [(coord 0).hasFDerivAt.fderiv]
    exact neg_neg_iff_pos.mp h

theorem past_strict {x v : Vec} (hx : x ∈ U)
    (hv : (orientedData Lorentz.flat time).null x v) :
    0 < fderiv ℝ Q x v := by
  have ht : FutureTimelike η e x :=
    ⟨neg_pos.mp hx.2.2.1,(eta_time _).trans_lt (neg_lt_zero.mpr hx.1)⟩
  have hs : Lorentzian η := lorentz_signature Lorentz.flat (x := x) (mem_univ _)
  have hn := hs.future_pair (unit_time.trans_lt (by norm_num)) ht hv
  rw [Q_deriv]
  exact mul_pos_of_neg_of_neg (by norm_num) hn

def patch : A.SlabChart where
  i := ()
  L := region
  physical := by
    intro x hx hΩ hm
    rw [chart.base_target]
    exact physical hx hΩ hm
  barrier := by
    refine ⟨0,le_rfl,fun x hx hΩ hm v hv => ?_⟩
    rw [neg_zero,zero_mul,zero_mul]
    exact (past_strict (physical hx hΩ hm) hv).le

def slab : A.Slab where
  T x := x.val 0
  Ω x := Ω x.val
  m x := Q x.val
  atlas := {patch}
  finite := finite_singleton _

theorem covers (x : U) : slab.covers x := by
  refine ⟨patch,mem_singleton _,?_,U_K x.property,x.property.2.2.1,
    conformal x.property.2.2.2,EventuallyEq.rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩
  exact (chart.base_source ()).symm ▸ mem_univ x

def sequence : A.SlabSequence where
  stage := fun _ => 0
  last := 0
  bound := fun _ => le_rfl
  future := by
    intro k x
    refine ⟨(),fun _ => -(k : ℝ),Eventually.of_forall fun y => ?_⟩
    refine ⟨?_,?_,differentiableAt_const _,fun v _ => by simp⟩
    · exact (chart.base_source ()).symm ▸ mem_univ y
    simp
  slab := fun _ => slab
  covers := covers

/-- Every positive physical affine duration, in every null direction
at every interior event. No explicit geodesic formula is used. -/
theorem nc : A.NC := sequence.nc

end Diamond
end Vacuum.Global
