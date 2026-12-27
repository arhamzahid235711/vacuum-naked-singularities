module

public import Vacuum.Geometry.MetricDet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The actual sqrt(−det g) density in spacetime coordinates. The
coordinate divergence of the densitized current is precisely this
factor times its Levi-Civita divergence.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

def coordinateDiv (X : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i, D (axis i) (fun y => X y i) x

namespace Lorentz

variable (M : Lorentz) {x : Vec} {X : Vec → Vec}

def volumeDensity (x : Vec) := Real.sqrt (-M.detG x)

def densitize (X : Vec → Vec) (x : Vec) := M.volumeDensity x • X x

theorem volume_pos (hx : x ∈ M.domain) : 0 < M.volumeDensity x :=
  Real.sqrt_pos_of_pos (neg_pos.mpr (M.detG_neg hx))

theorem volume_regular (hx : x ∈ M.domain) : ContDiffAt ℝ 2 M.volumeDensity x :=
  (M.detG_regular hx).neg.sqrt (neg_pos.mpr (M.detG_neg hx)).ne'

theorem volume_diff (hx : x ∈ M.domain) : DifferentiableAt ℝ M.volumeDensity x :=
  (M.volume_regular hx).differentiableAt (by norm_num)

theorem D_volume (hx : x ∈ M.domain) (a : Vec) :
    D a M.volumeDensity x = M.volumeDensity x * ∑ i, M.Γ x a (axis i) i := by
  have hp := neg_pos.mpr (M.detG_neg hx)
  have hd := (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt x
    (M.detG_diff hx).neg.hasFDerivAt
  have he : D a M.volumeDensity x =
      (1/(2*M.volumeDensity x)) * D a (fun y => -M.detG y) x :=
    DFunLike.congr_fun hd.fderiv a
  have hz : D a (fun y => -M.detG y) x = -D a M.detG x := by
    rw [D,fderiv_fun_neg,neg_apply]; rfl
  rw [he,hz,M.D_detG hx]
  have hs : M.volumeDensity x ^ 2 = -M.detG x := Real.sq_sqrt hp.le
  have hu := (M.volume_pos hx).ne'
  field_simp
  linear_combination -(∑ i, M.Γ x a (axis i) i) * hs

theorem densitize_diff (hx : x ∈ M.domain) (hX : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (M.densitize X) x := (M.volume_diff hx).fun_smul hX

theorem div_coordinate (hx : x ∈ M.domain) (hX : DifferentiableAt ℝ X x) :
    M.divergence X x = coordinateDiv X x + ∑ i, M.Γ x (X x) (axis i) i := by
  simp only [divergence,cov,D_id,id_eq,Pi.add_apply,Finset.sum_add_distrib,coordinateDiv,
    D_component _ _ hX,M.Γ_symm hx (axis _) (X x)]

theorem volume_divergence (hx : x ∈ M.domain) (hX : DifferentiableAt ℝ X x) :
    coordinateDiv (M.densitize X) x = M.volumeDensity x * M.divergence X x := by
  rw [M.div_coordinate hx hX]
  have hd (i : Fin 4) : D (axis i) (fun y => M.densitize X y i) x =
      M.volumeDensity x * D (axis i) (fun y => X y i) x + D (axis i) M.volumeDensity x * X x i := by
    rw [D_component _ _ (M.densitize_diff hx hX),D_component _ _ hX]
    unfold densitize
    rw [D_smul _ (M.volume_diff hx) hX]
    rfl
  have hs : ∑ i, D (axis i) M.volumeDensity x * X x i = D (X x) M.volumeDensity x :=
    sum_diagonal _ _
  simp only [coordinateDiv,hd,Finset.sum_add_distrib,← Finset.mul_sum,hs,M.D_volume hx (X x)]
  ring

end Lorentz
end Vacuum.Geometry
