module

public import Vacuum.Exterior.PolarLipschitz

/-!
The two physical sky charts and their common domain
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

def inversion (x : Label) : Label := (4/r2 x) • x

variable {x : Label} {s z : ℝ}

theorem radial_pos (hx : x ≠ 0) : 0 < r2 x :=
  lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) (sup_r2 x)

theorem inverted_radius (hx : x ≠ 0) : r2 (inversion x) = 16/r2 x := by
  have h := radial_pos hx
  change ((4/r2 x)*x 0)^2 + ((4/r2 x)*x 1)^2 = _
  rw [mul_pow,mul_pow,← mul_add,← r2]
  field_simp
  ring

theorem inversion_ne (hx : x ≠ 0) : inversion x ≠ 0 :=
  smul_ne_zero (div_ne_zero (by norm_num) (radial_pos hx).ne') hx

theorem twice (hx : x ≠ 0) : inversion (inversion x) = x := by
  have h := radial_pos hx
  rw [inversion,inverted_radius hx,inversion,smul_smul,
    show 4/(16/r2 x)*(4/r2 x) = 1 by field_simp;ring,one_smul]

theorem inverted_weight (hx : x ≠ 0) :
    w (inversion x) = 1-w x := by
  have h := radial_pos hx
  unfold w
  rw [inverted_radius hx]
  field_simp
  ring

theorem inverted_lat (hx : x ≠ 0) (s : ℝ) :
    lat (-s) (inversion x) = lat s x := by
  rw [lat,lat,inverted_weight hx]
  ring

theorem inverted_sky (hx : x ≠ 0) (s : ℝ) :
    sky (-s) (inversion x) = sky s x := by
  have h := radial_pos hx
  have he (i : Fin 2) : w (inversion x) * inversion x i = w x*x i := by
    rw [inverted_weight hx,inversion,Pi.smul_apply,smul_eq_mul,w]
    field_simp
    ring
  rw [sky,sky,inverted_lat hx,he,he]

theorem inversion_smooth (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n inversion x :=
  (contDiffAt_const.div (by unfold r2;fun_prop) (radial_pos hx).ne').smul contDiffAt_id

theorem sky_inj (hs : s^2 = 1) (x : Label) : Function.Injective (fderiv ℝ (sky s) x) := by
  intro v u he
  by_contra hh
  have ht := norm_sky hs x (v-u)
  rw [map_sub,he,sub_self,norm_zero,zero_pow (by decide)] at ht
  exact (mul_pos (pow_pos (w_pos x) 2) (radial_pos (sub_ne_zero.mpr hh))).ne ht

theorem inverted_drift (hs : s^2 = 1) (J : ℝ → Jet) (hx : x ≠ 0) :
    fderiv ℝ inversion x (drift s J x) = drift (-s) J (inversion x) := by
  have hn : (-s)^2 = 1 := by rwa [neg_sq]
  have he : sky (-s) ∘ inversion =ᶠ[𝓝 x] sky s := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact inverted_sky hy s
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((sky_smooth 1 _).differentiable one_ne_zero _)
    ((inversion_smooth hx 1).differentiableAt one_ne_zero)] at hd
  apply sky_inj hn
  rw [chart_velocity hn,inverted_sky hx,← chart_velocity hs,
    ← hd,ContinuousLinearMap.comp_apply]

def other (z s : ℝ) : Set Label := {x | s*(lat s x - z) ≤ 0}

theorem other_closed (z s : ℝ) : IsClosed (other z s) := by
  have hw := (w_smooth 0).continuous
  exact isClosed_le (by unfold lat;fun_prop) continuous_const

theorem other_ne (hz : |z| < 1) (hs : s^2 = 1) (hx : x ∈ other z s) : x ≠ 0 := by
  rintro rfl
  have he : lat s 0 = s := by norm_num [lat,w,r2]
  change s * (lat s 0 - z) ≤ 0 at hx
  rw [he,mul_sub,← sq,hs] at hx
  have h := pole_margin hz (show (-s)^2 = 1 by rwa [neg_sq])
  linarith

theorem to_side (hz : |z| < 1) (hs : s^2 = 1) :
    MapsTo inversion (other z s) (side z (-s)) := by
  intro y hy
  change 0 ≤ -s * (lat (-s) (inversion y) - z)
  rw [inverted_lat (other_ne hz hs hy),neg_mul]
  exact neg_nonneg.mpr hy

end Rotation
end Vacuum.Exterior
