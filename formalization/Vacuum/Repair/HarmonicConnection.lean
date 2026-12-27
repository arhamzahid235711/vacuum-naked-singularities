module

public import Vacuum.Repair.PrincipalRicci

/-!
# Christoffels of the evolved metric and the derivative of its inverse
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def gauge (U : Column Entry) (i : Four) : Scalar4 := traceChrist i ∘ datum U

variable {T R : ℝ} {p : Space} {U : Column Entry} {x : Vec}

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma inv_eq (x : Vec) (i j : Four) :
    invg h.M x i j = upper i j (current U x) := rfl

lemma inv_partial (hx : x ∈ h.M.domain) (a i j : Four) :
    P a (upper i j ∘ current U) x = raisedD a i j (datum U x) := by
  rw [P,D_comp _ ((smooth_upper (h.good_at hx).signature i j).differentiableAt (by simp))
      ((h.current_reg hx).differentiableAt (by simp)),h.variation_eq hx]
  rfl

lemma current_partial (hx : x ∈ h.M.domain) (a : Four) (i : Entry) :
    P a (fun y => current U y i) x = variation a (datum U x) i := by
  rw [← h.variation_eq hx,P,D,D,fderiv_apply ((h.current_reg hx).differentiableAt (by simp))]
  rfl

lemma current_component (hx : x ∈ h.M.domain) (i : Entry) :
    ContDiffAt ℝ ∞ (fun y => current U y i) x :=
  contDiffAt_pi.mp (h.current_reg hx) i

lemma ge_eq (i j : Four) : ge h.M i j = fun x =>
    minkowski (unit4 i) (unit4 j) + (current U x (i,j)+current U x (j,i))/2 :=
  funext fun _ => metric_entry _ i j

lemma metric_partial (hx : x ∈ h.M.domain) (a i j : Four) :
    P a (ge h.M i j) x = entryDeriv a i j (datum U x) := by
  have h₁ := h.current_component hx (i,j)
  have h₂ := h.current_component hx (j,i)
  have hh := (h₁.add h₂).div_const 2
  rw [h.ge_eq,P,D_add _ (differentiableAt_const _)
    (hh.differentiableAt (by simp)),D_const,zero_add]
  change P a (fun y => (current U y (i,j)+current U y (j,i))/2) x = _
  rw [P_half a (h₁.add h₂),P,D_add _ (h₁.differentiableAt (by simp))
    (h₂.differentiableAt (by simp)),entryDeriv,mean,
    ← h.current_partial hx,← h.current_partial hx]
  rfl

lemma lc_value (hx : x ∈ h.M.domain) (l i j : Four) :
    lc h.M l i j x = christ l i j (datum U x) := by
  rw [lc_eq hx,h.metric_partial hx,h.metric_partial hx,h.metric_partial hx]
  rfl

lemma lc_agree (hx : x ∈ h.M.domain) (l i j : Four) :
    lc h.M l i j =ᶠ[𝓝 x] christ l i j ∘ datum U :=
  (h.M.isOpen.eventually_mem hx).mono fun _ hy => h.lc_value hy _ _ _

lemma rm_value (hx : x ∈ h.M.domain) (i j k l : Four) :
    h.M.rm x (unit4 k) (unit4 j) (unit4 l) (unit4 i) =
      P k (lc h.M l i j) x - P j (lc h.M l i k) x + quadraticR i j k l (datum U x) := by
  rw [curvature_formula hx]
  simp only [h.lc_value hx,h.inv_eq]
  rfl

end Reduced

end Einstein
end Vacuum.Repair
