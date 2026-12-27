module

public import Vacuum.Repair.HarmonicModel
public import Vacuum.Geometry.CovariantCurvature

/-!
# Minkowski coordinates and Cartesian derivative conversion on the PDE cylinder
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def pack : Event ≃L[ℝ] Vec :=
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := fun z => Fin.cons z.1 z.2.ofLp
    invFun := fun v => (v 0,WithLp.toLp 2 (fun i : Index => v i.succ))
    map_add' := by
      intro z w
      ext i
      cases i using Fin.cases <;> rfl
    map_smul' := by
      intro c z
      ext i
      cases i using Fin.cases <;> rfl
    left_inv := by intro z; rfl
    right_inv := by intro x; ext i; cases i using Fin.cases <;> rfl
  } : Event ≃ₗ[ℝ] Vec)

abbrev unit4 := Vacuum.Geometry.axis
abbrev Scalar4 := Vec → ℝ

@[simp] lemma pack_time (z : Event) : pack z 0 = z.1 := rfl
@[simp] lemma pack_space (z : Event) (i : Index) : pack z i.succ = z.2 i := rfl
@[simp] lemma unpack_time (x : Vec) : (pack.symm x).1 = x 0 := rfl
@[simp] lemma unpack_space (x : Vec) (i : Index) : (pack.symm x).2 i = x i.succ := rfl

@[simp] lemma unit_pack (a : Four) : pack (direction (slit a)) = unit4 a := by
  ext j
  cases a using Fin.cases <;> cases j using Fin.cases <;>
    simp [direction,unit4,eq_comm]

@[simp] lemma unit_unpack (a : Four) : pack.symm (unit4 a) = direction (slit a) := by
  rw [← unit_pack,pack.symm_apply_apply]

def P (a : Four) (f : Scalar4) := D (unit4 a) f

variable {x : Vec} {z : Event} {f : Scalar4} {F : Spacetime}

lemma P_comm (a b : Four) (h : ContDiffAt ℝ ∞ f x) : P a (P b f) x = P b (P a f) x :=
  D_swap _ _ (contDiffAt_infty.mp h 2)

lemma P_smooth (a : Four) (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (P a f) x :=
  D_regular _ h (by simp)

lemma P_pack (a : Four) (h : SmoothAt F z) : P a (F ∘ pack.symm) (pack z) = del (slit a) F z := by
  have hd : DifferentiableAt ℝ F (pack.symm (pack z)) := by
    rw [pack.symm_apply_apply]
    exact h.differentiableAt (by simp)
  unfold P D
  rw [fderiv_comp _ hd pack.symm.differentiableAt,ContinuousLinearEquiv.fderiv]
  change fderiv ℝ F (pack.symm (pack z)) (pack.symm (unit4 a)) = _
  rw [pack.symm_apply_apply,unit_unpack]
  rfl

lemma del_pack (a : Four) (h : ContDiffAt ℝ ∞ f (pack z)) :
    del (slit a) (f ∘ pack) z = P a f (pack z) := by
  unfold del
  rw [fderiv_comp _ (h.differentiableAt (by simp)) pack.differentiableAt,
    ContinuousLinearEquiv.fderiv]
  change fderiv ℝ f (pack z) (pack (direction (slit a))) = _
  rw [unit_pack]
  rfl

def current (U : Column Entry) (x : Vec) := evaluate U (pack.symm x)
def datum (U : Column Entry) (x : Vec) := arguments U (pack.symm x)

variable {U : Column Entry}

@[simp] lemma current_pack (U : Column Entry) (z : Event) : current U (pack z) = evaluate U z := by
  simp [current]

@[simp] lemma datum_pack (U : Column Entry) (z : Event) : datum U (pack z) = arguments U z := by
  simp [datum]

lemma current_smooth (h : ∀ i, SmoothAt (U i) (pack.symm x)) :
    ContDiffAt ℝ ∞ (current U) x :=
  (smooth_evaluate h).comp x pack.symm.contDiff.contDiffAt

lemma current_deriv (h : ∀ i, SmoothAt (U i) (pack.symm x)) (a : Four) :
    D (unit4 a) (current U) x = variation a (datum U x) := by
  obtain ⟨z,rfl⟩ := pack.surjective x
  rw [pack.symm_apply_apply] at h
  have hd (i) : DifferentiableAt ℝ (U i ∘ pack.symm) (pack z) := by
    exact (show DifferentiableAt ℝ (U i) (pack.symm (pack z)) from
      (pack.symm_apply_apply z).symm ▸ (h i).differentiableAt (by simp)).comp _
        pack.symm.differentiableAt
  rw [datum_pack,D,show current U = fun x i => (U i ∘ pack.symm) x from rfl,fderiv_pi hd]
  ext i
  change P a (U i ∘ pack.symm) (pack z) = _
  rw [P_pack _ (h i)]
  cases a using Fin.cases with
  | zero => exact del_time (h i)
  | succ k => exact del_space (h i) k

end Einstein
end Vacuum.Repair
