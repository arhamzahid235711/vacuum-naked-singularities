module

public import Vacuum.Global.ModelSky
public import Vacuum.Global.DiamondSlab

/-!
# Affine parameter on the marked boundary of the vacuum model

The bounded compactified coordinate r and the physical launch time s
are distinct. The acceleration below is computed from the physical
metric, including the conformal correction at every positive s.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Diamond
open Geometry

local notation "η" => Geometry.minkowski

def r (s : ℝ) : ℝ := s / (1 + 2*s)
def speed (s : ℝ) : ℝ := ((1 + 2*s)^2)⁻¹
def accel (s : ℝ) : ℝ := -4 / (1 + 2*s)^3

def point (s : ℝ) (v : Vec) : Vec := r s • v
def σ (ξ : Sky) (p : Pars) : Vec := point p.1 (ξ.sky p.2)

variable {s : ℝ} {v : Vec}

theorem den_pos (h : 0 ≤ s) : 0 < 1 + 2*s := by linarith

theorem r_regular (h : 0 ≤ s) : ContDiffAt ℝ 3 r s :=
  contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (den_pos h).ne'

theorem den_deriv (s : ℝ) : HasDerivAt (fun u : ℝ => 1 + 2*u) 2 s := by
  simpa using (((hasDerivAt_id' s).const_mul 2).const_add 1)

theorem r_deriv (h : 0 ≤ s) : HasDerivAt r (speed s) s := by
  have hd := (hasDerivAt_id' s).div (den_deriv s) (den_pos h).ne'
  convert hd using 1
  · rfl
  unfold speed
  ring

theorem speed_deriv (h : 0 ≤ s) : HasDerivAt speed (accel s) s := by
  have hn := (den_pos h).ne'
  have hd := ((den_deriv s).pow 2).inv (pow_ne_zero _ hn)
  convert hd using 1
  · rfl
  unfold accel
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem r_pos (h : 0 < s) : 0 < r s := div_pos h (den_pos h.le)

theorem r_bound (h : 0 ≤ s) : r s < 1/2 := by
  rw [r,div_lt_iff₀ (den_pos h)]
  linarith

theorem speed_pos (h : 0 ≤ s) : 0 < speed s := inv_pos.mpr (sq_pos_of_pos (den_pos h))

theorem point_time (hv : v ∈ skySet) : point s v 0 = r s := by
  simp [point,hv.1]

theorem point_null (hv : v ∈ skySet) : Q (point s v) = 0 := by
  simp [point,Q,hv.2]

theorem point_factor (hs : 0 ≤ s) (hv : v ∈ skySet) :
    Ω (point s v) = (1 + 2*s)⁻¹ := by
  have hn := (den_pos hs).ne'
  simp [point,Ω,Q,show timeAxis 0 = 1 from rfl,eta_time,time_eta,hv.1,hv.2,r]
  field_simp
  ring

theorem point_inside (hs : 0 ≤ s) (hv : v ∈ skySet) : point s v ∈ metric.domain := by
  change 0 < Ω (point s v)
  rw [point_factor hs hv]
  exact inv_pos.mpr (den_pos hs)

theorem σ_regular (ξ : Sky) (hs : 0 ≤ s) (y : Label) :
    ContDiffAt ℝ 3 (σ ξ) (s,y) :=
  ((r_regular hs).comp (s,y) contDiffAt_fst).smul
    ((ξ.sky_regular y).comp (s,y) contDiffAt_snd)

theorem radial_K (ξ : Sky) (hs : 0 ≤ s) (y : Label) :
    D radial (σ ξ) (s,y) = speed s • ξ.sky y := by
  have h := (((σ_regular ξ hs y).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := ray y) s (ray_deriv y s))
  exact h.unique ((r_deriv hs).smul_const (ξ.sky y))

theorem D_K (ξ : Sky) (hs : 0 < s) (y : Label) :
    D radial (D radial (σ ξ)) (s,y) = accel s • ξ.sky y := by
  have h := (D_diff radial ((σ_regular ξ hs.le y).of_le (by norm_num))).hasFDerivAt.comp_hasDerivAt
    (f := ray y) s (ray_deriv y s)
  apply h.unique
  refine ((speed_deriv hs.le).smul_const (ξ.sky y)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs] with u hu
  exact radial_K ξ hu.le y

theorem angular_J (ξ : Sky) (hs : 0 ≤ s) (b : Label) :
    D (angular b) (σ ξ) (s,0) = r s • D b ξ.sky 0 := by
  have h := D_comp (f := slice s) b
    ((σ_regular ξ hs 0).differentiableAt (by norm_num)) (slice_diff s 0)
  rw [D_slice] at h
  unfold slice at h
  rw [← h]
  exact DFunLike.congr_fun (((ξ.sky_regular 0).differentiableAt (by norm_num)).hasFDerivAt.const_smul
    (r s)).fderiv b

theorem velocity_null (hs : 0 ≤ s) (hv : v ∈ skySet) :
    (orientedData metric time).null (point s v) (speed s • v) := by
  have hp : 0 < Ω (point s v) := point_inside hs hv
  constructor
  · change metric.g _ _ _ = 0
    simp [metric_apply,hv.2]
  change metric.g _ timeAxis _ < 0
  rw [metric_apply,map_smul,smul_eq_mul,eta_time,hv.1]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr hp))
    (mul_neg_of_pos_of_neg (speed_pos hs) (by norm_num))

theorem null_symbol (hs : 0 ≤ s) (hv : v ∈ skySet) :
    metric.Γ (point s v) (speed s • v) (speed s • v) = -(accel s • v) := by
  have hh := (conformal (point_inside hs hv)).null_connection (velocity_null hs hv)
  change Lorentz.flat.Γ _ _ _ - metric.Γ _ _ _ = _ at hh
  rw [Lorentz.flat_Γ] at hh
  simp only [zero_apply,zero_sub] at hh
  apply neg_eq_iff_eq_neg.mp
  rw [hh,smul_smul,Ω_deriv,point_factor hs hv]
  congr 1
  have hn := (den_pos hs).ne'
  simp [point,eta_time,hv.1,hv.2,speed,accel]
  field_simp
  ring

theorem affine (ξ : Sky) (hs : 0 < s) (y : Label) :
    metric.cov (σ ξ) radial (D radial (σ ξ)) (s,y) = 0 := by
  rw [Lorentz.cov,D_K ξ hs y,radial_K ξ hs.le y]
  have hv : ξ.sky y ∈ skySet := ⟨ξ.sky_time y,ξ.sky_light y⟩
  change _ + metric.Γ (point s (ξ.sky y)) _ _ = _
  rw [null_symbol hs.le hv,add_neg_cancel]

end Vacuum.Global.Diamond
