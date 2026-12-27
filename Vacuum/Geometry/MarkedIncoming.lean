module

public import Vacuum.Geometry.MarkedScalars
public import Vacuum.Geometry.ShearEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Recovery of the remaining incoming second form in the MG comparison.
With one index raised its difference solves a matrix commutator equation.
The commutator drops out of the differentiated trace of the square.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

/-- The covariant difference equation after matching the expansions. -/
def crossDifference (G H W : Screen) : Screen :=
  W * mixed G H + H * mixed G W - rate (mixed G H) • W

theorem mixed_cross_difference (G H W : Screen) :
    G⁻¹ * (crossDifference G H W - (2:ℝ) • H * mixed G W) =
      mixed G W * mixed G H - mixed G H * mixed G W -
        rate (mixed G H) • mixed G W := by
  rw [crossDifference, mul_sub, mul_sub, mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, ← mul_assoc G⁻¹ W, ← mul_assoc G⁻¹ H, two_smul]
  unfold mixed
  abel

theorem commutator_energy {Y : ℝ → Screen} {t : ℝ} {A : Screen}
    (hd : HasScreenDerivAt Y (Y t * A - A * Y t - rate A • Y t) t) :
    HasDerivAt (fun s => (Y s * Y s).trace) (-A.trace * (Y t * Y t).trace) t := by
  have h := (hd.mul hd).trace
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, rate] at h
  rw [← mul_assoc (Y t) A, ← mul_assoc (Y t) (Y t), Matrix.trace_mul_comm _ A,
    mul_assoc A] at h
  convert h using 1
  ring

/-- Exact conservation after weighting by the area density. -/
theorem weighted_cross_energy {G W : ℝ → Screen} {t : ℝ} {H : Screen}
    (dG : HasScreenDerivAt G ((2:ℝ) • H) t) (hp : 0 < (G t).det)
    (dW : HasScreenDerivAt W (crossDifference (G t) H (W t)) t) :
    HasDerivAt (fun s => area (G s)^2 *
      (mixed (G s) (W s) * mixed (G s) (W s)).trace) 0 t := by
  have hd := dG.inv_mul dW hp.ne'
  change HasScreenDerivAt (fun s => mixed (G s) (W s))
    ((G t)⁻¹ * (crossDifference (G t) H (W t) - (2:ℝ) • H * mixed (G t) (W t))) t at hd
  rw [mixed_cross_difference] at hd
  have he := ((area_rate dG hp).fun_pow 2).fun_mul (commutator_energy hd)
  convert he using 1 <;> try rfl
  simp only [Function.comp_apply, rate]
  norm_num
  ring

/-- Only convergence of tY to zero is needed at the vertex. -/
theorem cross_energy_zero {φ : ℝ → ℝ} {Y : ℝ → Screen} {d : ℝ}
    (hφ : Tendsto (fun s => φ s / s) (𝓝[>] 0) (𝓝 d))
    (hY : Tendsto (fun s => s • Y s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => φ s ^ 2 * (Y s * Y s).trace) (𝓝[>] 0) (𝓝 0) := by
  have h := (hφ.pow 2).mul (limit_trace (hY.mul hY))
  rw [zero_mul, Matrix.trace_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have := (show 0 < s from hs).ne'
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  field_simp

namespace Launch.MarkedAgreement

variable {M M' : Lorentz} {C : Launch M} {C' : Launch M'}
    {a : Fin 2 → Label} {U : Set Pars} {p : Pars} {t : ℝ} {y : Label}
    (e : MarkedAgreement C C' a U)
include e

local notation "ang" => (angular ∘ a)
local notation "G" => C.gamma a
local notation "G'" => C'.gamma a
local notation "H" => C.direct a
local notation "H'" => C'.direct a
local notation "Z" => C.zeta a
local notation "Z'" => C'.zeta a
local notation "B" => C.conjugateForm a
local notation "B'" => C'.conjugateForm a

theorem incomingSource_sub (hp : p ∈ U) :
    incomingSource ang G H B Z p - incomingSource ang G' H' B' Z' p =
      crossDifference (G p) (H p) (B p - B' p) := by
  have hr : rate (mixed (G' p) (B' p)) = rate (mixed (G p) (B p)) :=
    congrArg (· / 2) (e.otherExpansion_eq hp).symm
  rw [incomingSource, incomingSource, hr, ← e.symmetricD_eq hp, ← e.covectorSquare_eq hp,
    ← e.gauss_eq hp, ← e.gamma_eq hp, ← e.direct_eq hp, crossDifference]
  simp only [mixed, sub_mul, mul_sub, smul_sub]
  abel

theorem cross_deriv (hp : (t,y) ∈ U) :
    HasScreenDerivAt (fun s => B (s,y) - B' (s,y))
      (crossDifference (G (t,y)) (H (t,y)) (B (t,y) - B' (t,y))) t := by
  rw [← e.incomingSource_sub hp]
  exact ((e.left _ hp).constraints e.vac).2.2.1.sub ((e.right _ hp).constraints e.vac').2.2.1

theorem cross_trace (hp : p ∈ U) : (mixed (G p) (B p - B' p)).trace = 0 := by
  have h := e.otherExpansion_eq hp
  change (mixed (G p) (B p)).trace = (mixed (G' p) (B' p)).trace at h
  rw [← e.gamma_eq hp] at h
  rw [mixed, mul_sub, Matrix.trace_sub, sub_eq_zero]
  exact h


theorem cross_initial (hp : (t,y) ∈ U) :
    Tendsto (fun s => s • mixed (G (s,y)) (B (s,y) - B' (s,y))) (𝓝[>] 0) (𝓝 0) := by
  have hq : 0 < (C.directionMetric a y).det := e.immersed (t,y) hp
  have he : C.directionMetric a y = C'.directionMetric a y := e.direction_eq (p := (t,y)) hp
  have hq' : 0 < (C'.directionMetric a y).det := he ▸ hq
  have h := (C.conjugateForm_ratio (e.left _ hp).2.1 hq).sub
    (C'.conjugateForm_ratio (e.right _ hp).2.1 hq')
  rw [he,sub_self] at h
  have hd : Tendsto (fun s => s⁻¹ • (B (s,y) - B' (s,y))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [smul_sub] using h
  have hr := C.raised_ratio (F := fun s => B (s,y) - B' (s,y)) (e.left _ hp).2.1 hq hd
  rw [show mixed (C.directionMetric a y) 0 = 0 by simp [mixed]] at hr
  exact hr

theorem cross_selfadjoint (hp : p ∈ U) :
    (G p * mixed (G p) (B p - B' p)).transpose = G p * mixed (G p) (B p - B' p) := by
  rw [mixed_cancel (e.left _ hp).2.2.ne']
  ext i j
  rw [Matrix.transpose_apply,Matrix.sub_apply,Matrix.sub_apply]
  exact congrArg₂ (· - ·) ((e.left _ hp).cut.incoming_symm j i)
    ((e.right _ hp).cut.incoming_symm j i)

/-- The entire other second form is fixed by the marked conformal data. -/
theorem conjugateForm_eq (hp : p ∈ U) : B p = B' p := by
  obtain ⟨t,y⟩ := p
  let W := fun s => B (s,y) - B' (s,y)
  let Y := fun s => mixed (G (s,y)) (W s)
  let E := fun s => area (G (s,y))^2 * (Y s * Y s).trace
  have h := e.left (t,y) hp
  have h0 : Tendsto E (𝓝[>] 0) (𝓝 0) :=
    cross_energy_zero (C.area_ratio_sky a h.2.1) (Y := Y) (e.cross_initial hp)
  have hd (s : ℝ) (hs : s ∈ Ioc 0 t) : HasDerivAt E 0 s := by
    have hu : (s,y) ∈ U := e.radial_down (t,y) hp s hs
    have h' := e.left (s,y) hu
    exact weighted_cross_energy ((h'.constraints e.vac).1) h'.2.2 (e.cross_deriv hu)
  have he := constant_from_tip h.1.1 hd h0
  have hv := (mul_eq_zero.mp (show area (G (t,y))^2 * (Y t * Y t).trace = 0 from he)).resolve_left
    (pow_ne_zero 2 (area_pos h.2.2).ne')
  have hg : (G (t,y)).transpose = G (t,y) := M.gram_symm h.cut.inside _
  have hz := (shear_energy_zero hg h.2.2 (e.cross_selfadjoint hp) (e.cross_trace hp)).mp hv
  rw [← sub_eq_zero, ← mixed_cancel h.2.2.ne' (B (t,y) - B' (t,y)), hz, mul_zero]

end Launch.MarkedAgreement
end Vacuum.Geometry
