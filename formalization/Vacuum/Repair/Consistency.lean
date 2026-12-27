module

public import Vacuum.Repair.RawDerivative

/-!
# Propagation of all auxiliary derivative identities on the full cylinder
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R : ℝ} {p : Space} {z : Event}
    {H : Band Q r} {Y : Column (Node ι)}

def Compatible (Q : Model ι) (Y : Column (Node ι)) (z : Event) : Prop :=
  ∀ d i, rays d Y i z = Q.scale d (evaluate (field Y) z) * along d (field Y i) z

def Aligned (Q : Model ι) (p : Space) (R : ℝ) (Y : Column (Node ι)) : Prop :=
  ∀ x, ‖x-p‖ < R → Compatible Q Y (0,x)

def gradient (U : Column ι) (z : Event) : First ι
  | none => fun i => td (U i) z
  | some k => fun i => sd k (U i) z

def arguments (U : Column ι) (z : Event) : Inputs ι := (evaluate U z,gradient U z)

omit [Fintype ι] in
lemma raw_value (h : Compatible Q Y z) (d : Beam) (i : ι)
    (hp : 0 < Q.scale d (evaluate (field Y) z)) :
    Q.raw d (evaluate Y z) i = along d (field Y i) z := by
  change (Q.scale d (evaluate (field Y) z))⁻¹ * rays d Y i z = _
  rw [h d i,inv_mul_cancel_left₀ hp.ne']

namespace Development
variable (h : Solves H.law T p R Y) (hi : Aligned Q p R Y)
include h hi

theorem recovered_gradient (hz : z ∈ cyl T p R) (d : Beam) (i : ι) :
    Q.raw d (evaluate Y z) i = along d (field Y i) z := by
  let f := fun t => Q.raw d (evaluate Y (t,z.2)) i - along d (field Y i) (t,z.2)
  have hd (s) (hs : s ∈ Ioo (-T) T) : HasDerivAt f 0 s := by
    have hz' : (s,z.2) ∈ cyl T p R := ⟨abs_lt.mpr hs,hz.2⟩
    exact ((raw_deriv h hz' d i).fun_sub (directional_deriv h hz' d i)).congr_deriv
      (sub_self _)
  have hT := (abs_nonneg _).trans_lt hz.1
  have h₀ : (0:ℝ) ∈ Ioo (-T) T := by simp [hT]
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo ..).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) (abs_lt.mp hz.1) h₀
  have hz₀ : (0,z.2) ∈ cyl T p R := ⟨abs_lt.mpr h₀,hz.2⟩
  have hv : f 0 = 0 :=
    sub_eq_zero.mpr (raw_value (hi _ hz.2) d i (scalar_pos h hz₀ d))
  exact sub_eq_zero.mp (he.trans hv)

theorem compatible (hz : z ∈ cyl T p R) : Compatible Q Y z := by
  intro d i
  rw [← recovered_gradient h hi hz]
  change _ = Q.scale d (evaluate (field Y) z) *
    ((Q.scale d (evaluate (field Y) z))⁻¹ * rays d Y i z)
  rw [mul_inv_cancel_left₀ (scalar_pos h hz d).ne']

lemma recovered_inputs (hz : z ∈ cyl T p R) :
    inputs (evaluate Y z) = arguments (field Y) z := by
  apply Prod.ext
  · rfl
  funext k i
  cases k with
  | none => exact (field_deriv h hz i).symm
  | some k =>
    change 2 * rays (.inl k) Y i z = sd k (field Y i) z
    rw [compatible h hi hz,axis_along,Model.scale,multiplier_axis]
    ring

end Development

end Hyper
end Vacuum.Repair
