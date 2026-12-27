module

public import Vacuum.Band.Constraint
public import Vacuum.Optical.Flat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# An actual orthonormal stereographic screen on a Minkowski cone

The parameter y ranges over a two-dimensional patch. The screen
basis varies with y but is kept fixed along each affine generator.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Geometry.FlatCone

/-- Inverse stereographic coordinates, including the regular pole. -/
theorem recover (y : Label) : 0 < 1 + sky y 3 ∧
    (2 * sky y 1 / (1 + sky y 3), 2 * sky y 2 / (1 + sky y 3)) = (y 0,y 1) := by
  have hd := den_pos y
  have hh : 1 + sky y 3 = 8 / den y := by
    simp [sky]
    field_simp
    unfold den
    ring
  rw [hh]
  refine ⟨by positivity,?_⟩
  simp [sky]
  constructor <;> field_simp <;> ring

theorem sky_injective : Function.Injective sky := by
  intro x y he
  have h := (recover x).2
  rw [he,(recover y).2] at h
  ext i
  fin_cases i
  · exact (congrArg Prod.fst h).symm
  exact (congrArg Prod.snd h).symm

def frame (y : Label) (i : Fin 2) := (den y/4) • basis i

theorem sky_row (y : Label) (i : Fin 2) :
    D (frame y i) sky y = ![0,
      basis i 0 - 2*y i*y 0 / den y,
      basis i 1 - 2*y i*y 1 / den y,
      -4*y i / den y] := by
  let v := fun s : ℝ => y + s • frame y i
  have hv : HasDerivAt v (frame y i) 0 := by
    simpa [v] using ((hasDerivAt_id' (0:ℝ)).smul_const (frame y i)).const_add y
  have hd := ((sky_c3 y).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hv (by simp [v])
  apply hd.unique
  have h (j : Fin 2) : HasDerivAt (fun s => v s j) (frame y i j) 0 := hasDerivAt_pi.mp hv j
  have hx := (h 0).fun_pow 2
  have hy := (h 1).fun_pow 2
  have hd' := ((hasDerivAt_const (0:ℝ) (4:ℝ)).fun_add hx).fun_add hy
  have hn : 4 + (v 0 0)^2 + (v 0 1)^2 ≠ 0 := by simpa [v,den] using (den_pos y).ne'
  have hden := den_pos y
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · exact hasDerivAt_const 0 1
  · convert ((h 0).const_mul 4).fun_div hd' hn using 1 <;> try rfl
    fin_cases i <;> simp [v,frame,basis,den] <;> unfold den at hden <;> field_simp
  · convert ((h 1).const_mul 4).fun_div hd' hn using 1 <;> try rfl
    fin_cases i <;> simp [v,frame,basis,den] <;> unfold den at hden <;> field_simp
  · convert (((hasDerivAt_const (0:ℝ) (4:ℝ)).fun_sub hx).fun_sub hy).fun_div hd' hn using 1 <;> try rfl
    fin_cases i <;> simp [v,frame,basis,den] <;> unfold den at hden <;> field_simp <;> ring

theorem unit_frame {T : ℝ} (hT : 0 < T) (y : Label) :
    (launch T hT).UnitBasis y (frame y) := by
  intro i j
  change minkowski (D (frame y i) sky y) (D (frame y j) sky y) = _
  have hd := den_pos y
  rw [sky_row,sky_row]
  fin_cases i <;> fin_cases j <;>
    simp [minkowski_apply, sign, Fin.sum_univ_four, basis] <;> field_simp <;> unfold den <;> ring

theorem metric_frame {T : ℝ} (hT : 0 < T) (y : Label) (t : ℝ) :
    (launch T hT).metric (frame y) y t = t^2 • (1 : Screen) := by
  have hv (b : Label) : D (angular b) F (t,y) = t • D b sky y := by
    have h := D_comp (f := slice t) b
      ((regular (t,y)).differentiableAt (by norm_num)) (slice_diff t y)
    rw [D_slice] at h
    unfold slice at h
    rw [← h]
    exact DFunLike.congr_fun (((sky_c3 y).differentiableAt
      (by norm_num)).hasFDerivAt.const_smul t).fderiv b
  ext i j
  change minkowski (D (angular (frame y i)) F (t,y)) (D (angular (frame y j)) F (t,y)) =
    t^2 * (1 : Screen) i j
  have hh : minkowski (D (frame y i) sky y) (D (frame y j) sky y) = (1 : Screen) i j :=
    unit_frame hT y i j
  simp only [hv, map_smul, smul_apply, smul_eq_mul, hh]
  ring

end Vacuum.Geometry.FlatCone
