module

public import Vacuum.Geometry.RoundAtlas
public import Vacuum.Exterior.Inversion
public import Vacuum.Instability.Directions

/-!
Conversion between the radius-one orientation-preserving angular
cells used by the optical PDE and the radius-two marked labels.
The south chart reflects one coordinate. This reverses the
azimuth generator, even though its coefficient as a function of
physical height is the same at both poles.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Meridian

open Geometry Spin Spherical Round Global Exterior Rotation Instability

def lift (s : ℝ) (z : Point) : Label := ![2*z 0,2*s*z 1]

def drop (s : ℝ) (y : Label) : Point := ![y 0/2,s*y 1/2]

variable {s : ℝ} (hs : s^2 = 1)

include hs

theorem drop_lift (z : Point) : drop s (lift s z) = z := by
  ext i
  fin_cases i <;> simp [lift,drop]
  linear_combination z 1 * hs

theorem lift_drop (y : Label) : lift s (drop s y) = y := by
  ext i
  fin_cases i <;> simp [lift,drop]
  · ring
  · linear_combination y 1 * hs

theorem radius (z : Point) : r2 (lift s z) = 4 * radialSq z := by
  simp [lift,r2,radialSq,mul_pow,hs]
  ring

theorem crossover (z : Point) : inversion (lift s z) = lift (-s) (Round.invert z) := by
  rw [inversion,radius hs]
  ext i
  fin_cases i <;> simp [lift,Round.invert,div_eq_mul_inv] <;> ring

theorem scaling (z : Point) : 2 * w (lift s z) = Round.scale z := by
  rw [w,radius hs,Round.scale,weight,radialSq]
  field_simp
  ring

def origin (s : ℝ) : Sky := if s = 1 then north else south

omit hs in
theorem pole_gap : south.w = ![0,0,0,2] := by
  ext i
  fin_cases i <;> norm_num [south,Sky.w,north,FlatCone.sky,FlatCone.den]

theorem reflect (u : Vec) : (origin s).reflect u = ![u 0,u 1,u 2,s*u 3] := by
  rcases sq_eq_one_iff.mp hs with h|h
  · subst s
    rw [origin,ite_eq_left rfl,Sky.reflect_apply,show north.w = 0 from sub_self _]
    ext i
    fin_cases i <;> simp
  subst s
  rw [origin,ite_eq_right (by norm_num),Sky.reflect_apply,pole_gap]
  ext i
  fin_cases i <;> norm_num [minkowski_eq_mink,mink]
  ring

omit hs in
theorem den (y : Label) : FlatCone.den y = 4+r2 y := by
  unfold FlatCone.den r2
  ring

theorem marked (y : Label) :
    (skyChart (origin s) y).val =
      ![1,w y*y 0,w y*y 1,lat s y] := by
  change (origin s).reflect (FlatCone.sky y) = _
  rw [reflect hs]
  ext i
  fin_cases i <;> simp [FlatCone.sky,den,lat,w,r2] <;> field_simp
  ring_nf
  simp

theorem signed_height (z : Point) :
    lat s (lift s z) = s * (Round.scale z - 1) := by
  rw [lat,scaling hs]

theorem marked_lift (z : Point) :
    (skyChart (origin s) (lift s z)).val =
      ![1,Round.scale z*z 0,Round.scale z*(s*z 1),s*(Round.scale z-1)] := by
  rw [marked hs,signed_height hs,← scaling hs]
  ext i
  fin_cases i <;> simp [lift] <;> ring

omit hs in
theorem spin_flip (z : Point) :
    drop s (Instability.rotate (lift s z)) =
      Round.flow ⟨0,0,-s⟩ z := by
  ext i
  fin_cases i <;> simp [drop,Instability.rotate,lift,Round.flow,X,Y,phase] <;> ring

theorem angular_velocity (J : ℝ → Axial.Jet) (z : Point) :
    let j := J (s*(Round.scale z-1))
    drop s (Rotation.drift s J (lift s z)) =
      (-s*j.p) • z + j.h • Round.flow ⟨0,0,-s⟩ z := by
  intro j
  rw [Rotation.drift,signed_height hs]
  dsimp only
  change drop s ![-s*j.p*lift s z 0-j.h*lift s z 1,-s*j.p*lift s z 1+j.h*lift s z 0] =
    (-s*j.p) • z + j.h • Round.flow ⟨0,0,-s⟩ z
  ext i
  fin_cases i <;> simp [drop,lift,Round.flow,X,Y,phase]
  · ring
  linear_combination -s * j.p * z 1 * hs

theorem round_form (z a b : Point) :
    Instability.form (Instability.round (lift s z)) (lift s a) (lift s b) =
      Round.scale z ^ 2 * (a 0*b 0 + a 1*b 1) := by
  rw [Instability.round,den,← w,← scaling hs]
  simp [Instability.form,Fin.sum_univ_two,lift]
  ring_nf
  rw [hs]
  ring

end Vacuum.Cap.Meridian
