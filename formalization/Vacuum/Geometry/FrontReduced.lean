module

public import Vacuum.Geometry.FrontBracket
import Mathlib.Tactic.Ring

/-! Restricting the damped equation to tangential coordinates before
commuting. The nonlinear shifts are the actual angular components of
the normalized frame, and the coefficient lambda commutes exactly. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ContDiff

def shift (E : Tetrad) (i : Slot) (x : Vec) : ℂ := ↑(E 1 x i)

def factor (p : ℕ) (x : Vec) : ℂ := ↑(((p:ℝ)+1) / x 1)

def free (p : ℕ) (F : Scalar) (x : Vec) := du 1 F x + factor p x * F x

def reduced (p : ℕ) (E : Tetrad) (F : Scalar) (x : Vec) :=
  free p F x + advect 2 (shift E 2) F x + advect 3 (shift E 3) F x

variable {x : Vec} {n : ℕ} {F G : Scalar} {E : Tetrad} {I : List Direction}

theorem shift_velocity (E : Tetrad) {i : Slot} (hi : Horizontal i) :
    shift E i = Defect.velocities.field (1,i) (Calc.velocity E) := by
  funext y
  rcases hi with rfl|rfl <;> simp [Defect.velocities,Calc.velocity,field,shift]

theorem shift_reg (he : ContDiffAt ℝ n (E 1) x) (i : Slot) :
    ContDiffAt ℝ n (shift E i) x :=
  ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp he i)

theorem factor_coeff (p : ℕ) : Calc.coeff (factor p) :=
  Calc.coeff.real fun _ hx => contDiffAt_const.div (coord 1).contDiff.contDiffAt hx.2.ne'

theorem free_reg (p : ℕ) (hx : x ∈ Calc.patch)
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) : ContDiffAt ℝ n (free p F) x :=
  (du_reg hf 1).add (((factor_coeff p x hx).of_le (by simp)).mul
    (hf.of_le (Nat.cast_le.mpr (Nat.le_succ _))))

theorem advect_reg (i : Slot) (hb : ContDiffAt ℝ n G x)
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) : ContDiffAt ℝ n (advect i G F) x :=
  hb.mul (du_reg hf i)

theorem reduced_reg (p : ℕ) (hx : x ∈ Calc.patch) (he : ContDiffAt ℝ n (E 1) x)
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F x) : ContDiffAt ℝ n (reduced p E F) x :=
  ((free_reg p hx hf).add (advect_reg _ (shift_reg he _) hf)).add
    (advect_reg _ (shift_reg he _) hf)

theorem reduced_eq (p : ℕ) (F : Scalar) (hu : E 1 x 0 = 0) (hv : E 1 x 1 = 1) :
    damped p E F x = reduced p E F x := by
  have ha : E 1 x = axis 1 + E 1 x 2 • axis 2 + E 1 x 3 • axis 3 := by
    ext i
    fin_cases i <;> simp [axis,hu,hv]
  unfold damped
  rw [ha]
  simp [reduced,free,shift,advect,du,D,conormal,real_smul,factor]
  ring

theorem factor_zero (p : ℕ) (hx : x ∈ Calc.patch) {i : Slot} (hi : Horizontal i) :
    du i (factor p) x = 0 := by
  have hp : (coord 1) x ≠ 0 := hx.2.ne'
  have ha : DifferentiableAt ℝ (fun t : ℝ => ((p:ℝ)+1)/t) ((coord 1) x) :=
    differentiableAt_const _ |>.div differentiableAt_id hp
  change D _ (ofRealCLM ∘ ((fun t : ℝ => ((p:ℝ)+1)/t) ∘ coord 1)) x = 0
  rw [D_comp _ ofRealCLM.differentiableAt (ha.comp x (coord 1).differentiableAt),
    D_comp _ ha (coord 1).differentiableAt]
  have hm : D (conormal i x) (coord 1) x = 0 := by
    rcases hi with rfl|rfl <;> simp [D,conormal,axis]
  rw [hm]
  simp [D]

theorem turn_factor (p : ℕ) (b : Direction) (m : ℝ) (hx : x ∈ Calc.patch)
    (hf : DifferentiableAt ℝ F x) :
    turn b m (fun y => factor p y * F y) x = factor p x * turn b m F x := by
  have hh (i : Slot) (hi : Horizontal i) :
      du i (fun y => factor p y * F y) x = factor p x * du i F x := by
    unfold du
    rw [D_product ((factor_coeff p).diff hx) hf,
      show D (conormal i x) (factor p) x = 0 from factor_zero p hx hi]
    ring
  simp only [turn,hh 2 (.inl rfl),hh 3 (.inr rfl)]
  ring

end Vacuum.Geometry.Spin.Spherical.Round.Front
