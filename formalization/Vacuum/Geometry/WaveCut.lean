module

public import Vacuum.Geometry.WaveRays
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A concrete range of regular cuts and an actual focal point along
the north ray of the vacuum plane wave. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.PlaneWave

open Real Set

theorem north_J (κ t : ℝ) (b : Label) :
    D (angular b) (position κ) (t,0) =
      embed 0 0 (b 0*sinh (κ*(2*t))/(2*κ)) (b 1*sin (κ*(2*t))/(2*κ)) := by
  let v := fun s : ℝ => s • b
  have hv : HasDerivAt v b 0 := by simpa [v] using (hasDerivAt_id' (0:ℝ)).smul_const b
  have hr := (hasDerivAt_const (0:ℝ) t).prodMk hv
  have hd := ((position_regular κ (t,0)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hr (by simp [v])
  have h (i : Fin 2) : HasDerivAt (fun s => v s i) (b i) 0 := hasDerivAt_pi.mp hv i
  have hx := (h 0).fun_pow 2
  have hy := (h 1).fun_pow 2
  have hd' := ((hasDerivAt_const (0:ℝ) (4:ℝ)).fun_add hx).fun_add hy
  have hu : HasDerivAt (fun s => speed (v s)*t) 0 0 := by
    have hn : 4 + (v 0 0)^2 + (v 0 1)^2 ≠ 0 := (FlatCone.den_pos _).ne'
    simpa [speed,FlatCone.den,v] using
      (((hasDerivAt_const (0:ℝ) (8:ℝ)).fun_div hd' hn).mul_const t)
  have hw := hu.const_mul κ
  have h₂ := hw.const_mul 2
  have hz := ((hx.fun_mul h₂.sinh).fun_add (hy.fun_mul h₂.sin)).div_const (8*κ)
  have ha := ((h 0).fun_mul hw.sinh).div_const (2*κ)
  have hb := ((h 1).fun_mul hw.sin).div_const (2*κ)
  have hv0 : v 0 = 0 := by simp [v]
  have hp : speed 0 = 2 := by norm_num [speed,FlatCone.den]
  norm_num [hv0,hp] at hz ha hb
  exact hd.unique (embed_deriv hu hz ha hb)

theorem north_metric {κ T : ℝ} (hk : κ ≠ 0) (hT : 0 < T) (t : ℝ) :
    (launch hk T hT).metric FlatCone.basis 0 t =
    !![(sinh (κ*(2*t))/(2*κ))^2,0;0,(sin (κ*(2*t))/(2*κ))^2] := by
  ext i j
  change (space κ).g (position κ (t,0)) (D (angular (FlatCone.basis i)) (position κ) (t,0))
    (D (angular (FlatCone.basis j)) (position κ) (t,0)) = _
  rw [north_J,north_J,space,Wave.Profile.g_apply,ell_embed]
  fin_cases i <;> fin_cases j <;>
    simp [minkowski_apply,sign,Fin.sum_univ_four,embed,FlatCone.basis,pow_two]

theorem pre_focal {κ t T : ℝ} (hk : 0 < κ) (hT : 0 < T) (ht : 0 < t)
    (ht' : t < π/(2*κ)) :
    0 < ((launch hk.ne' T hT).metric FlatCone.basis 0 t).det := by
  rw [north_metric,Matrix.det_fin_two]
  have hx : 0 < sinh (κ*(2*t)) := sinh_pos_iff.mpr (by positivity)
  have hy : 0 < sin (κ*(2*t)) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 2*κ)).mp ht'])
  simp
  positivity

theorem focal {κ T : ℝ} (hk : 0 < κ) (hT : 0 < T) :
    ((launch hk.ne' T hT).metric FlatCone.basis 0 (π/(2*κ))).det = 0 := by
  have he : κ * (2 * (π/(2*κ))) = π := by field_simp
  rw [north_metric,Matrix.det_fin_two,he]
  simp

end Vacuum.Geometry.PlaneWave
