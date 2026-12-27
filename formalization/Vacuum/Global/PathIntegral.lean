module

public import Vacuum.Global.PathSuperposition
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Integration on a fixed compact time interval

Treat indefinite integration from zero as a bounded linear operator.
The interval extends past both −1 and 1, so ordinary two-sided time
derivatives apply at those two evaluation parameters.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Paths

abbrev Window := ↥(Icc (-2:ℝ) 2)

def cut := projIcc (-2:ℝ) 2 (by norm_num)

theorem cut_continuous : Continuous cut := continuous_projIcc

theorem cut_val {s : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) : (cut s).val = s :=
  congrArg Subtype.val (projIcc_of_mem (by norm_num) hs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def primitive (α : C(Window,E)) (s : ℝ) :=
  ∫ t in (0:ℝ)..s, α (cut t)

theorem primitive_deriv (α : C(Window,E)) (s : ℝ) :
    HasDerivAt (primitive α) (α (cut s)) s := by
  have hc := α.continuous.comp cut_continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

variable (E) in
def integrate : C(Window,E) →L[ℝ] C(Window,E) :=
  let L : C(Window,E) →ₗ[ℝ] C(Window,E) :=
    { toFun := fun α => ⟨fun s => primitive α s.val,
        (continuous_iff_continuousAt.mpr (fun s => (primitive_deriv α s).continuousAt)).comp
          continuous_subtypeVal⟩
      map_add' := fun α β => ContinuousMap.ext fun s =>
        intervalIntegral.integral_add
          ((α.continuous.comp cut_continuous).intervalIntegrable 0 s.val)
          ((β.continuous.comp cut_continuous).intervalIntegrable 0 s.val)
      map_smul' := fun c α => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul c (α ∘ cut) }
  L.mkContinuous 2 fun α => by
    apply (ContinuousMap.norm_le (L α) (mul_nonneg (by norm_num) (norm_nonneg α))).mpr
    intro t
    have h₁ : ‖primitive α t.val‖ ≤ ‖α‖ * |t.val - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => α.norm_coe_le_norm (cut s))
    have ht : |t.val| ≤ 2 := abs_le.mpr t.property
    rw [sub_zero] at h₁
    rw [mul_comm]
    exact h₁.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

theorem integrate_cut (α : C(Window,E)) {s : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) :
    integrate E α (cut s) = primitive α s := by
  change primitive α (cut s).val = _
  rw [cut_val hs]

theorem integrate_zero (α : C(Window,E)) : integrate E α (cut 0) = 0 := by
  rw [integrate_cut α (by constructor <;> norm_num),primitive]
  exact intervalIntegral.integral_same

theorem integrate_deriv (α : C(Window,E)) {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (integrate E α ∘ cut) (α (cut s)) s := by
  apply (primitive_deriv α s).congr_of_eventuallyEq
  exact (isOpen_Ioo.eventually_mem hs).mono fun _ ht => integrate_cut α (Ioo_subset_Icc_self ht)

end Vacuum.Global.Paths
