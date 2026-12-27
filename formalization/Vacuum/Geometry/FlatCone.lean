module

public import Vacuum.Geometry.Vertex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An actual affine cone in Minkowski spacetime. The angular coordinates are
stereographic, scaled so their coordinate basis is unit at the north pole.
The construction works on any prescribed finite affine interval.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.FlatCone

open Set Lorentz

def den (y : Label) : ℝ := 4 + (y 0)^2 + (y 1)^2

theorem den_pos (y : Label) : 0 < den y := by unfold den; positivity

def sky (y : Label) : Vec :=
  ![1, 4 * y 0 / den y, 4 * y 1 / den y, (4 - (y 0)^2 - (y 1)^2) / den y]

theorem light (y : Label) : minkowski (sky y) (sky y) = 0 := by
  have h := (den_pos y).ne'
  simp [minkowski_apply, Fin.sum_univ_four, sky, sign]
  field_simp
  unfold den
  ring

theorem sky_c3 (y : Label) : ContDiffAt ℝ 3 sky y := by
  have h := (den_pos y).ne'
  have d : ContDiffAt ℝ 3 den y := by unfold den; fun_prop
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [sky] <;> fun_prop (disch := exact h)

/-- Cartesian realization. -/
def F (p : Pars) : Vec := p.1 • sky p.2

theorem regular (p : Pars) : ContDiffAt ℝ 3 F p := by
  exact (contDiffAt_id.fst).smul ((sky_c3 p.2).comp p contDiffAt_id.snd)

theorem velocity (p : Pars) : D radial F p = sky p.2 := by
  have h := ((regular p).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := ray p.2) p.1 (ray_deriv p.2 p.1)
  have h' : HasDerivAt (F ∘ ray p.2) (sky p.2) p.1 := by
    simpa [F, ray, Function.comp_def] using (hasDerivAt_id' p.1).smul_const (sky p.2)
  exact h.unique h'

theorem affine (p : Pars) : flat.cov F radial (D radial F) p = 0 := by
  have h := ((D_diff radial ((regular p).of_le (by norm_num))).hasFDerivAt.comp_hasDerivAt
    (f := ray p.2) p.1 (ray_deriv p.2 p.1))
  have e : (D radial F ∘ ray p.2) = fun _ => sky p.2 := funext fun _ => velocity _
  rw [e] at h
  have h' : D radial (D radial F) p = 0 := h.unique (hasDerivAt_const p.1 _)
  simp [cov, h']

def launch (T : ℝ) (hT : 0 < T) : Launch flat where
  T := T
  duration := hT
  U := univ
  open_labels := isOpen_univ
  o := 0
  E := ContinuousLinearEquiv.refl ℝ Vec
  ortho := fun _ _ => rfl
  sky := sky
  time := fun _ _ => rfl
  light := fun y _ => light y
  σ := F
  point := fun y _ => zero_smul ℝ (sky y)
  velocity := fun _ _ => velocity _
  inside := fun _ _ _ _ => mem_univ _
  regular := fun _ _ _ _ => regular _
  affine := fun _ _ _ _ => affine _

theorem sky_north (b : Label) : D b sky 0 = ![0,b 0,b 1,0] := by
  let v := fun s : ℝ => s • b
  have hv : HasDerivAt v b 0 := by simpa [v] using (hasDerivAt_id' (0:ℝ)).smul_const b
  have hd := ((sky_c3 0).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hv (by simp [v])
  apply hd.unique
  have h (i : Fin 2) : HasDerivAt (fun s => v s i) (b i) 0 := hasDerivAt_pi.mp hv i
  have hx := (h 0).fun_pow 2
  have hy := (h 1).fun_pow 2
  have hd' := ((hasDerivAt_const (0:ℝ) (4:ℝ)).fun_add hx).fun_add hy
  have hn : 4 + (v 0 0)^2 + (v 0 1)^2 ≠ 0 := (den_pos _).ne'
  have algebra (x : ℝ) : 4 * x * 4 / 4^2 = x := by ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const 0 1
  · simpa [sky, den, v, Function.comp_def, algebra] using ((h 0).const_mul 4).fun_div hd' hn
  · simpa [sky, den, v, Function.comp_def, algebra] using ((h 1).const_mul 4).fun_div hd' hn
  · simpa [sky, den, v, Function.comp_def, algebra] using
      (((hasDerivAt_const (0:ℝ) (4:ℝ)).fun_sub hx).fun_sub hy).fun_div hd' hn

def basis (i : Fin 2) : Label := Pi.single i 1

theorem unit {T : ℝ} (hT : 0 < T) : (launch T hT).UnitBasis 0 basis := by
  intro i j
  change minkowski (D (basis i) sky 0) (D (basis j) sky 0) = _
  rw [sky_north, sky_north]
  fin_cases i <;> fin_cases j <;>
    simp [minkowski_apply, sign, Fin.sum_univ_four, basis]

theorem J (b : Label) (t : ℝ) :
    D (angular b) F (t,0) = t • D b sky 0 := by
  have h := D_comp (f := slice t) b
    ((regular (t,0)).differentiableAt (by norm_num)) (slice_diff t 0)
  rw [D_slice] at h
  have d := (sky_c3 0).differentiableAt (by norm_num)
  unfold slice at h
  rw [← h]
  exact DFunLike.congr_fun (d.hasFDerivAt.const_smul t).fderiv b

theorem metric {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (launch T hT).metric basis 0 t = t^2 • (1 : Screen) := by
  ext i j
  change minkowski (D (angular (basis i)) F (t,0)) (D (angular (basis j)) F (t,0)) =
    t^2 * (1 : Screen) i j
  have h : minkowski (D (basis i) sky 0) (D (basis j) sky 0) = (1 : Screen) i j := unit hT i j
  simp only [J, map_smul, smul_apply, smul_eq_mul, h]
  ring

theorem regular_cut {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 < t) :
    0 < ((launch T hT).metric basis 0 t).det := by
  rw [metric, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
  positivity

theorem outward {T : ℝ} (hT : 0 < T) :
    HasDerivWithinAt (area ∘ (launch T hT).metric basis 0) 1 (Ici 0) 0 :=
  (launch T hT).area_initial (mem_univ _) (unit hT)

theorem area_eq {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : 0 ≤ t) :
    area ((launch T hT).metric basis 0 t) = t := by
  rw [metric, area, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq ht]

theorem conformal_eq {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : 0 < t) :
    conformal ((launch T hT).metric basis 0 t) = 1 := by
  rw [conformal, area_eq hT t ht.le, metric, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem shear_eq {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : 0 < t) :
    cutShear ((launch T hT).metric basis 0) t = 0 := by
  have eq : conformal ∘ (launch T hT).metric basis 0 =ᶠ[nhds t] fun _ => 1 :=
    (isOpen_Ioi.eventually_mem ht).mono fun s hs => conformal_eq hT s hs
  have hz := ((HasScreenDerivAt.const 1 t).congr eq).sdiff_eq
  rw [cutShear, shear, hz, mul_zero, smul_zero]

theorem curvature_eq {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    markedCurvature ((launch T hT).metric basis 0) t = 0 := by
  have h := (launch T hT).optical_equations flat_vacuum ht (mem_univ _)
    (a := basis) (regular_cut hT ht.1)
  rw [h.2, tidal]
  have hz : flat.extreme (launch T hT).σ radial (angular ∘ basis) (t,0) = 0 := by
    ext i j
    simp [extreme, block, rm]
  rw [hz, mul_zero]

end Vacuum.Geometry.FlatCone
