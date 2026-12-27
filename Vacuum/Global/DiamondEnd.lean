module

public import Vacuum.Global.DiamondRay
public import Vacuum.Global.AdapterLaunch

/-!
# A complete marked end in the compactified vacuum model

The vertex, initial frame and parameter are common to all launch
charts. Every normalized sky direction and every positive affine cut
is represented. The induced metric in a unit frame is exactly s² I.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal
namespace Vacuum.Global.Diamond
open Geometry

local notation "η" => Geometry.minkowski

variable {s d : ℝ}

theorem metric_origin (u v : Vec) : metric.g 0 u v = η u v := by
  rw [metric_apply]
  have h : Ω 0 = 1 := by rw [Ω,sub_zero,Q,unit_time,neg_neg]
  simp [h]

def launch (ξ : Sky) (hd : 0 < d) : Launch metric where
  T := d
  duration := hd
  U := univ
  open_labels := isOpen_univ
  o := 0
  E := ContinuousLinearEquiv.refl ℝ Vec
  ortho := metric_origin
  sky := ξ.sky
  time := fun y _ => ξ.sky_time y
  light := fun y _ => ξ.sky_light y
  σ := σ ξ
  point := fun y _ => by simp [σ,point,r]
  velocity := by
    intro y _
    rw [radial_K ξ le_rfl]
    simp [speed]
  inside := fun _ hs y _ => point_inside hs.1 ⟨ξ.sky_time y,ξ.sky_light y⟩
  regular := fun _ hs y _ => σ_regular ξ hs.1 y
  affine := fun _ hs y _ => affine ξ hs.1 y

theorem cut_metric (ξ : Sky) (hd : 0 < d) (hs : 0 ≤ s) :
    (launch ξ hd).metric FlatCone.basis 0 s = s^2 • (1 : Screen) := by
  ext i j
  change metric.g (σ ξ (s,0))
    (D (angular (FlatCone.basis i)) (σ ξ) (s,0))
    (D (angular (FlatCone.basis j)) (σ ξ) (s,0)) = s^2 * (1 : Screen) i j
  rw [metric_apply,angular_J ξ hs,angular_J ξ hs]
  have h : Ω (σ ξ (s,0)) = (1 + 2*s)⁻¹ :=
    point_factor hs ⟨ξ.sky_time _,ξ.sky_light _⟩
  rw [h,inv_inv]
  simp only [map_smul,smul_apply,smul_eq_mul,ξ.sky_unit]
  have hl := (den_pos hs).ne'
  unfold r
  field_simp

theorem regular_cut (ξ : Sky) (hd : 0 < d) (hs : 0 < s) :
    0 < ((launch ξ hd).metric FlatCone.basis 0 s).det := by
  rw [cut_metric ξ hd hs.le,Matrix.det_smul,Fintype.card_fin,Matrix.det_one]
  positivity

def V : Set Vec := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < Ω x}

theorem V_open : IsOpen V :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt continuous_const Ω_cont))

theorem point_V (ξ : Sky) (hs : 0 < s) : σ ξ (s,0) ∈ V := by
  have hv : ξ.sky 0 ∈ skySet := ⟨ξ.sky_time _,ξ.sky_light _⟩
  change point s (ξ.sky 0) ∈ V
  refine ⟨?_,?_,point_inside hs.le hv⟩
  · rw [point_time hv]; exact r_pos hs
  rw [point_time hv]
  exact (r_bound hs.le).trans (by norm_num)

def side (ξ : Sky) (hs : 0 < s) : A.MatchedSide metric time (σ ξ (s,0)) where
  i := ()
  U := V
  ρ := Q
  openU := V_open
  mem := point_V ξ hs
  subset := fun _ hx => hx.2.2
  oriented := oriented
  cont := Q_cont.continuousOn
  deriv := (Q_regular (n := 1) _).differentiableAt one_ne_zero
  positive := by
    rw [Q_deriv,time,time_eta]
    exact mul_pos_of_neg_of_neg (by norm_num) (neg_lt_zero.mpr (point_V ξ hs).1)
  inside := by
    intro x hx hq
    refine ⟨?_,rfl,oriented.time x hx.2.2⟩
    rw [chart.base_target]
    exact (show x ∈ U from ⟨hx.1,hx.2.1,hq,hx.2.2⟩)

theorem level (ξ : Sky) (p : Pars) : Q (σ ξ p) = 0 :=
  point_null ⟨ξ.sky_time p.2,ξ.sky_light p.2⟩

def family (s : ℝ) (hs : 0 < s) (ξ : Sky) : A.LaunchPatch s where
  M := metric
  C := launch ξ (show 0 < s+1 by linarith)
  y := 0
  a := FlatCone.basis
  T := time
  labels := mem_univ _
  time := ⟨hs,lt_add_of_pos_right s one_pos⟩
  positive := regular_cut ξ _ hs
  side := side ξ hs
  initial := (metric_origin timeAxis timeAxis).trans_lt (unit_time.trans_lt (by norm_num))
  level := Eventually.of_forall (level ξ)

theorem point_eq (hs : 0 < s) (ξ : Sky) : (family s hs ξ).point.x = point s ξ.val := by
  change point s (ξ.sky 0) = _
  rw [ξ.sky_center]

theorem outgoing_eq (hs : 0 < s) (ξ : Sky) :
    (family s hs ξ).point.screen.L = speed s • ξ.val := by
  rw [PhysicalAtlas.LaunchPatch.point_velocity]
  change D radial (σ ξ) (s,0) = _
  rw [radial_K ξ hs.le,ξ.sky_center]

def lengths : EndLength Sky := PhysicalAtlas.normalLengths (PhysicalAtlas.launchCuts family)

/-- All positive cuts and all normalized null directions are included. -/
theorem every_length : AllNormalsInfinite lengths :=
  nc.all_normals_infinite (PhysicalAtlas.launchCuts family)

theorem complete_end : CompleteEnd lengths := sequence.launch_end family

end Vacuum.Global.Diamond
