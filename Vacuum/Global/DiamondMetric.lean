module

public import Vacuum.Global.AdapterCurvature
public import Vacuum.Global.SingleChart

/-!
# A conformal vacuum model of the compactified slab hypotheses

The physical chart metric Ω⁻²η is the pullback of flat spacetime by
inversion about a timelike translate. Its compactifying factor is smooth
through the future boundary. This is a consistency example for the
geometric implications, unrelated to the singular reference family.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Diamond
open Geometry

local notation "η" => Geometry.minkowski
local notation "e" => timeAxis

theorem eta_time (v : Vec) : η e v = -v 0 := by
  rw [minkowski_eq_mink,mink_time_left]

theorem time_eta (v : Vec) : η v e = -v 0 := by rw [minkowski_symm,eta_time]

theorem unit_time : η e e = -1 := eta_time _

def Q (x : Vec) : ℝ := -η x x

def Ω (x : Vec) : ℝ := Q (e - x)

theorem Q_le (x : Vec) : Q x ≤ (x 0)^2 := by
  rw [Q,minkowski_eq_mink,mink]
  nlinarith only [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]

theorem Q_regular {n : WithTop ℕ∞} (x : Vec) : ContDiffAt ℝ n Q x :=
  (((contDiffAt_const (c := η)).clm_apply contDiffAt_id).clm_apply contDiffAt_id).neg

theorem Ω_regular {n : WithTop ℕ∞} (x : Vec) : ContDiffAt ℝ n Ω x :=
  (Q_regular _).comp x (contDiffAt_const.sub contDiffAt_id)

theorem Q_cont : Continuous Q :=
  continuous_iff_continuousAt.mpr fun x => (Q_regular (n := 1) x).continuousAt

theorem Ω_cont : Continuous Ω :=
  continuous_iff_continuousAt.mpr fun x => (Ω_regular (n := 1) x).continuousAt

theorem Q_deriv (x v : Vec) : fderiv ℝ Q x v = -2 * η x v := by
  have hd := (((hasFDerivAt_const (𝕜 := ℝ) η x).clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) x)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).neg
  have he := DFunLike.congr_fun hd.fderiv v
  change fderiv ℝ Q x v = _ at he
  rw [he]
  simp [minkowski_symm v x]
  ring

theorem Ω_deriv (x v : Vec) : fderiv ℝ Ω x v = 2 * η (e-x) v := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) e x).sub (hasFDerivAt_id (𝕜 := ℝ) x)
  have h := ((Q_regular (n := 1) (e-x)).differentiableAt one_ne_zero).hasFDerivAt.comp
    x hd
  have hh := h.fderiv
  change fderiv ℝ Ω x = _ at hh
  rw [hh]
  simp [Q_deriv]

def scale (r : ℝ) (hr : r ≠ 0) : Vec ≃L[ℝ] Vec where
  toFun v := r • v
  invFun v := r⁻¹ • v
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv v := inv_smul_smul₀ hr v
  right_inv v := smul_inv_smul₀ hr v
  continuous_toFun := continuous_const_smul _
  continuous_invFun := continuous_const_smul _

/-- The metric extends across the incoming marked boundary Ω>0, Q=0. -/
def metric : Lorentz where
  domain := {x | 0 < Ω x}
  isOpen := isOpen_lt continuous_const Ω_cont
  g x := ((Ω x)⁻¹)^2 • η
  regular x hx := by
    refine Lorentz.regular_by_eval (W := Covec) ?_
    intro a
    refine Lorentz.regular_by_eval (W := ℝ) ?_
    intro b
    simp only [smul_apply,smul_eq_mul]
    exact (((Ω_regular x).inv (ne_of_gt hx)).pow 2).mul contDiffAt_const
  tetrad x hx := by
    have hn : Ω x ≠ 0 := ne_of_gt hx
    refine ⟨scale (Ω x) hn,fun a b => ?_⟩
    change (((Ω x)⁻¹ ^ 2) • η) (Ω x • a) (Ω x • b) = _
    simp
    field_simp

theorem metric_apply (x u v : Vec) : metric.g x u v = (Ω x)⁻¹ ^ 2 * η u v := by
  simp [metric]

def time : Vec → Vec := fun _ => e

theorem oriented : Oriented metric time := by
  refine ⟨continuousOn_const,fun x hx => ?_⟩
  rw [metric_apply,time,unit_time]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr hx)) (by norm_num)

theorem flat_oriented : Oriented Lorentz.flat time :=
  ⟨continuousOn_const,fun _ _ => unit_time.trans_lt (by norm_num)⟩

/-- Inversion into ordinary Minkowski coordinates. -/
def inversion (x : Vec) : Vec := (Ω x)⁻¹ • (e-x)

theorem inversion_regular {x : Vec} (hx : 0 < Ω x) :
    ContDiffAt ℝ 2 inversion x :=
  ((Ω_regular x).inv hx.ne').smul (contDiffAt_const.sub contDiffAt_id)

theorem inversion_deriv {x : Vec} (hx : 0 < Ω x) (u : Vec) :
    fderiv ℝ inversion x u =
      -(Ω x)⁻¹ • u + (-(Ω x ^ 2)⁻¹ * (2 * η (e-x) u)) • (e-x) := by
  have hΩ := (Ω_regular (n := 1) x).differentiableAt one_ne_zero
  have hI := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hΩ.hasFDerivAt
  have h := hI.smul ((hasFDerivAt_const (𝕜 := ℝ) e x).sub (hasFDerivAt_id (𝕜 := ℝ) x))
  have hu := DFunLike.congr_fun h.fderiv u
  change fderiv ℝ inversion x u = _ at hu
  rw [hu]
  simp [Ω_deriv]


theorem inversion_metric {x : Vec} (hx : 0 < Ω x) (u v : Vec) :
    metric.g x u v = η (fderiv ℝ inversion x u) (fderiv ℝ inversion x v) := by
  have hq : η (e-x) (e-x) = -Ω x := (neg_neg _).symm
  rw [metric_apply,inversion_deriv hx,inversion_deriv hx]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,minkowski_symm u (e-x),hq]
  field_simp
  ring

theorem inversion_time {x : Vec} (hx : 0 < Ω x) :
    η e (fderiv ℝ inversion x e) < 0 := by
  have hq : Ω x ≤ ((e-x) 0)^2 := Q_le (e-x)
  rw [inversion_deriv hx,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    unit_time,time_eta,eta_time]
  field_simp
  nlinarith

theorem inversion_chart {x : Vec} (hx : x ∈ metric.domain) :
    ChartIsometry metric Lorentz.flat time time inversion x := by
  refine chartIsometry_of_metric oriented flat_oriented hx (mem_univ _)
    (inversion_regular hx) ?_ (inversion_time hx)
  filter_upwards [metric.isOpen.mem_nhds hx] with y hy
  exact inversion_metric hy

theorem vacuum : metric.IsVacuum := by
  intro x hx b c
  rw [← (inversion_chart hx).ricci b c]
  exact Lorentz.flat_vacuum _ (mem_univ _) _ _

theorem conformal {x : Vec} (hx : 0 < Ω x) :
    ConformalJet (orientedData metric time) (orientedData Lorentz.flat time) Ω x := by
  refine ⟨(oriented.regular hx).1,(flat_oriented.regular (mem_univ _)).1,hx,
    (Ω_regular (n := 1) x).differentiableAt one_ne_zero,?_,unit_time.trans_lt (by norm_num)⟩
  filter_upwards [Ω_cont.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
  change η = Ω y ^ 2 • ((Ω y)⁻¹ ^ 2 • η)
  rw [smul_smul,← mul_pow,mul_inv_cancel₀ hy.ne',one_pow,one_smul]

end Vacuum.Global.Diamond
