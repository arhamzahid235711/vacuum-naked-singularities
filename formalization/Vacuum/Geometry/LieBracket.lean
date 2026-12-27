module

public import Vacuum.Geometry.Along
import Mathlib.Tactic.Abel

/-!
Jacobi for actual coordinate brackets. The variation of a torsion-free
connection along a vector field is symmetric in its two lower entries.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

variable {X Y Z : Vec → Vec} {x : Vec}

theorem directional_diff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec → V} (hf : ContDiffAt ℝ 2 f x) (h : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (fun y => D (X y) f y) x :=
  ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply h

theorem D_br (u : Vec) (hX : ContDiffAt ℝ 2 X x) (hY : ContDiffAt ℝ 2 Y x) :
    D u (br X Y) x = D u (fun y => D (X y) Y y) x - D u (fun y => D (Y y) X y) x := by
  exact D_sub u (directional_diff hY (hX.differentiableAt (by norm_num)))
    (directional_diff hX (hY.differentiableAt (by norm_num)))

theorem br_jacobi (hX : ContDiffAt ℝ 2 X x) (hY : ContDiffAt ℝ 2 Y x)
    (hZ : ContDiffAt ℝ 2 Z x) :
    br X (br Y Z) x - br Y (br X Z) x = br (br X Y) Z x := by
  have hd := hX.differentiableAt (by norm_num)
  have he := hY.differentiableAt (by norm_num)
  have hf := hZ.differentiableAt (by norm_num)
  change (D (X x) (br Y Z) x - D (br Y Z x) X x) -
    (D (Y x) (br X Z) x - D (br X Z x) Y x) =
      D (br X Y x) Z x - D (Z x) (br X Y) x
  rw [D_br _ hY hZ,D_br _ hX hZ,D_br _ hX hY,← br_apply hX he hf,← br_apply hY hd hf,
    ← br_apply hZ hd he]
  abel

theorem br_left_sub (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (Z : Vec → Vec) :
    br (fun y => X y - Y y) Z x = br X Z x - br Y Z x := by
  unfold br
  rw [D_sub _ hX hY]
  simp only [D,map_sub]
  abel

theorem br_congr_left (he : X =ᶠ[𝓝 x] Y) (Z : Vec → Vec) : br X Z x = br Y Z x := by
  rw [br,br,he.self_of_nhds,D_congr he]

namespace Lorentz

variable (M : Lorentz)

def variation (Z X Y : Vec → Vec) (x : Vec) : Vec :=
  M.along X (br Y Z) x + M.along (br X Z) Y x - br (M.along X Y) Z x

theorem variation_symmetric (hx : x ∈ M.domain) (hX : ContDiffAt ℝ 2 X x)
    (hY : ContDiffAt ℝ 2 Y x) (hZ : ContDiffAt ℝ 2 Z x) :
    M.variation Z X Y x = M.variation Z Y X x := by
  have he : br X Y =ᶠ[𝓝 x] (fun y => M.along X Y y - M.along Y X y) :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => M.br_eq hy X Y
  have h := br_jacobi hX hY hZ
  rw [M.br_eq hx X (br Y Z),M.br_eq hx Y (br X Z),br_congr_left he,
    br_left_sub (M.along_diff hx (hX.differentiableAt (by norm_num)) hY)
      (M.along_diff hx (hY.differentiableAt (by norm_num)) hX)] at h
  unfold variation
  apply sub_eq_zero.mp
  calc
    _ = (M.along X (br Y Z) x - M.along (br Y Z) X x -
       (M.along Y (br X Z) x - M.along (br X Z) Y x)) -
        (br (M.along X Y) Z x - br (M.along Y X) Z x) := by abel
    _ = 0 := sub_eq_zero.mpr h

end Lorentz
end Vacuum.Geometry
