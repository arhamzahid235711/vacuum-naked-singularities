module

public import Vacuum.Global.MovingFrame

/-!
# Neighborhood estimates from components

All estimates are local around the fixed restart point. A moving
Lorentz frame need not be uniformly controlled away from this point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {E : Type*} [NormedAddCommGroup E]
  {p : Vec} {R : Vec → ℝ} {A : Vec → Vec} {f : Vec → E}
  {ι : Type*} [Fintype ι]

theorem sumO {a : ι → Vec → E} (h : ∀ i, a i =O[𝓝 p] R) :
    (fun y => ∑ i, a i y) =O[𝓝 p] R :=
  (IsBigO.sum (s := Finset.univ) (fun i _ => h i)).congr_left fun _ => Finset.sum_apply _ _ _

theorem sumo {a : ι → Vec → ℝ} (h : ∀ i, a i =o[𝓝 p] R) :
    (fun y => ∑ i, a i y) =o[𝓝 p] R :=
  (IsLittleO.sum (s := Finset.univ) (fun i _ => h i)).congr_left fun _ => Finset.sum_apply _ _ _

theorem scaleO {r : Vec → ℝ} (hr : ContinuousAt r p) (hf : f =O[𝓝 p] R)
    [NormedSpace ℝ E] : (fun y => r y • f y) =O[𝓝 p] R :=
  ((hr.tendsto.isBigO_one ℝ).smul hf).congr_right fun _ => one_smul _ _

theorem Oscale {r : Vec → ℝ} (hr : r =O[𝓝 p] R) (hf : ContinuousAt f p)
    [NormedSpace ℝ E] : (fun y => r y • f y) =O[𝓝 p] R :=
  (hr.smul (hf.tendsto.isBigO_one ℝ)).congr_right fun _ => mul_one _

theorem coeffO {r f : Vec → ℝ} (hr : ContinuousAt r p) (hf : f =O[𝓝 p] R) :
    (fun y => r y * f y) =O[𝓝 p] R := scaleO hr hf

theorem coeffo {r f : Vec → ℝ} (hr : ContinuousAt r p) (hz : r p = 0)
    (hf : f =O[𝓝 p] R) : (fun y => r y * f y) =o[𝓝 p] R := by
  have h : r =o[𝓝 p] (fun _ => (1:ℝ)) := (isLittleO_one_iff ℝ).mpr (hz ▸ hr.tendsto)
  exact (h.mul_isBigO hf).congr_right fun _ => one_mul _

theorem productO {f g : Vec → ℝ} (hr : ∀ x, 0 ≤ R x)
    (hf : f =O[𝓝 p] (fun x => Real.sqrt (R x)))
    (hg : g =O[𝓝 p] (fun x => Real.sqrt (R x))) :
    (fun y => f y * g y) =O[𝓝 p] R :=
  (hf.mul hg).congr_right fun x => Real.mul_self_sqrt (hr x)

theorem squareO {f : Vec → ℝ} (h : ∀ x, f x ^ 2 ≤ R x) :
    f =O[𝓝 p] (fun x => Real.sqrt (R x)) := by
  apply isBigO_of_le
  intro x
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.abs_le_sqrt (h x)

variable [NormedSpace ℝ E] {T : Vec → Vec →L[ℝ] E}

theorem applyO (ht : ContinuousAt T p) (ha : A =O[𝓝 p] R) :
    (fun y => T y (A y)) =O[𝓝 p] R := by
  apply IsBigO.trans (g := fun y => ‖T y‖ * ‖A y‖)
  · apply isBigO_of_le
    intro y
    exact ((T y).le_opNorm _).trans (Real.le_norm_self _)
  · exact coeffO ht.norm ha.norm_left

theorem axisO (h : ∀ i, (fun y => T y (axis i)) =O[𝓝 p] R)
    (ha : ContinuousAt A p) : (fun y => T y (A y)) =O[𝓝 p] R := by
  have hb (i) := scaleO ((continuous_apply i).continuousAt.comp ha) (h i)
  apply (sumO hb).congr_left
  intro y
  simpa only [Function.comp_apply,map_sum,map_smul] using congrArg (T y) (vec_expand (A y))

theorem frameO {M : Lorentz} {F : Vec → Matrix4}
    (hg : ContinuousAt M.g p) (hf : ContinuousAt F p)
    (he : ∀ᶠ x in 𝓝 p, Frame M x (F x))
    (h : ∀ i, (fun y => T y (column F i y)) =O[𝓝 p] R)
    (ha : ContinuousAt A p) : (fun y => T y (A y)) =O[𝓝 p] R := by
  have hc (i : Fin 4) : ContinuousAt (column F i) p := hf.clm_apply continuousAt_const
  have hb (i) := scaleO ((continuousAt_const (y := sign i)).mul
    ((hg.clm_apply ha).clm_apply (hc i))) (h i)
  apply (sumO hb).congr' _ EventuallyEq.rfl
  filter_upwards [he] with y hy
  simpa only [column,Pi.mul_apply,map_sum,map_smul] using congrArg (T y) (hy.expand (A y))

end Vacuum.Global.Restart
