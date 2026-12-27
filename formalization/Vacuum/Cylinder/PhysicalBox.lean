module

public import Vacuum.Cylinder.UnitEnergy

/-!
# Unscaling the time and space derivatives on a physical box
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

namespace System

variable {ι : Type} [Fintype ι] {m : ℕ} {q : Event} {ℓ M T t : ℝ} {x : Space}
  {S : System ι} {U : Wave.Field ι} {V : ℝ → Wave.Field ι}

def unitTime (q : Event) (ℓ t : ℝ) := (t-q.1)/ℓ
def unitSpace (q : Event) (ℓ : ℝ) (x : Space) := ℓ⁻¹ • (x-q.2)
def unscale (q : Event) (ℓ : ℝ) (V : ℝ → Wave.Field ι) (t : ℝ) : Wave.Field ι :=
  fun i x => V (unitTime q ℓ t) i (unitSpace q ℓ x)

theorem time_mem (hℓ : 0 < ℓ) (ht : |t-q.1| < T*ℓ) : |unitTime q ℓ t| < T := by
  rw [unitTime,abs_div,abs_of_pos hℓ]
  exact (div_lt_iff₀ hℓ).mpr ht

theorem space_mem (hℓ : 0 < ℓ) (hx : ‖x-q.2‖ ≤ 2*ℓ) : ‖unitSpace q ℓ x‖ ≤ 2 := by
  rw [unitSpace,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hℓ),inv_mul_le_iff₀ hℓ]
  rwa [mul_comm]

theorem unscaled_event (q : Event) (hℓ : 0 < ℓ) (t : ℝ) (x : Space) :
    atEvent q 0 ℓ (unitTime q ℓ t) (unitSpace q ℓ x) = (t,x) := by
  rw [atEvent,unitTime,unitSpace,mul_div_cancel₀ _ hℓ.ne',smul_inv_smul₀ hℓ.ne']
  exact Prod.ext (by simp) (by simp)

variable (P : UnitSolution S m q ℓ T M U V)
include P

theorem unscaled_init : unscale q ℓ V q.1 = fun i x => U i (unitSpace q ℓ x) := by
  funext i x
  simp [unscale,unitTime,P.init]

theorem unscaled_reg (hℓ : 0 < ℓ) (i : ι) (z : Event) (hz : |z.1-q.1| < T*ℓ) :
    ContDiffAt ℝ ∞ (fun y : Event => unscale q ℓ V y.1 i y.2) z := by
  let F := fun y : Event => (unitTime q ℓ y.1,unitSpace q ℓ y.2)
  have hf : ContDiff ℝ ∞ F := by unfold F unitTime unitSpace; fun_prop
  have hd := P.smooth i (F z) (time_mem hℓ hz)
  exact hd.comp z hf.contDiffAt

theorem unscaled_space (i : ι) (k : Index) (ht : |unitTime q ℓ t| ≤ T) (x : Space) :
    diff k (unscale q ℓ V t i) x =
    ℓ⁻¹ * diff k (V (unitTime q ℓ t) i) (unitSpace q ℓ x) := by
  have hu : HasFDerivAt (unitSpace q ℓ) (ℓ⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const q.2).const_smul ℓ⁻¹
  have hd := ((P.closed _ ht).1.smooth i).differentiable (by simp)
  have he := (hd _).hasFDerivAt.comp x hu
  change fderiv ℝ (V (unitTime q ℓ t) i ∘ unitSpace q ℓ) x (axis k) = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ (V (unitTime q ℓ t) i) (unitSpace q ℓ x)) ℓ⁻¹ (axis k)


theorem unscaled_time (hℓ : 0 < ℓ) (ht : |t-q.1| < T*ℓ) (i : ι) (hx : ‖x-q.2‖ ≤ 2*ℓ) :
    HasDerivAt (fun s => unscale q ℓ V s i x)
      (S.rhs (t,x) (unscale q ℓ V t) i x) t := by
  have h₀ := time_mem hℓ ht
  have hu : HasDerivAt (unitTime q ℓ) ℓ⁻¹ t := by
    simpa only [one_div] using! (((hasDerivAt_id' t).sub_const q.1).div_const ℓ)
  have hh := (P.solve _ h₀ i _ (space_mem hℓ hx)).comp t hu
  rw [unscaled_event q hℓ] at hh
  refine hh.congr_deriv ?_
  rw [unitRhs,rhs,add_mul,mul_right_comm ℓ,mul_inv_cancel₀ hℓ.ne',one_mul,Finset.sum_mul]
  refine congrArg (· + S.source (t,x) (atPoint (unscale q ℓ V t) x) i)
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [unscaled_space P _ _ h₀.le,mul_assoc,mul_comm _ ℓ⁻¹]
  rfl

end System
end Vacuum.Cylinder
