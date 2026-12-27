module

public import Vacuum.Geometry.ConormalWeights
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp

/-!
The coefficient list and weights in (9). All nine entries are the
actual connection components after removal of their polar values.
The weight is placed inside every conormal derivative in the norm.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex
open scoped ContDiff

inductive Entry
  | AL | BL | CL | Am | Bm | Cm | Abar | Bbar | Cbar
  deriving Fintype, DecidableEq

def Entry.extract (d : Deviations) : Entry → ℂ
  | .AL => d.AL
  | .BL => d.BL
  | .CL => d.CL
  | .Am => d.Am
  | .Bm => d.Bm
  | .Cm => d.Cm
  | .Abar => d.Abar
  | .Bbar => d.Bbar
  | .Cbar => d.Cbar

def Entry.exponent : Entry → ℝ
  | .CL => -(3/4)
  | .Bm | .Bbar => 1/6
  | _ => 0

def connectionField (M : Lorentz) (E : Tetrad) (i : Entry) (x : Vec) : ℂ :=
  Entry.extract (deviations M E x (polar x)) i

def scaledField (M : Lorentz) (E : Tetrad) (i : Entry) (x : Vec) : ℂ :=
  radial i.exponent x * connectionField M E i x

def geometrySum (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  Defect.velocitySum n (velocity E) x + ∑ i, sumSq n (scaledField M E i) x

def rho (x : Vec) : ℂ := ↑(polar x).ρ

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n k : ℕ}

theorem rho_coeff : coeff rho := by
  apply coeff.real
  intro x hx
  have hr : ContDiffAt ℝ ∞ radius x := by unfold radius; fun_prop
  exact contDiffAt_const.div hr (radius_pos hx.1).ne'

theorem polar_coeff : coeff (fun x => (polar x).Am) ∧ coeff (fun x => (polar x).Abar) := by
  have hr (x : Vec) : ContDiffAt ℝ ∞ radius x := by unfold radius; fun_prop
  have hp (x : Vec) (hx : x ∈ patch) : ContDiffAt ℝ ∞ (fun y => (polar y).p) x :=
    (coord 3).contDiff.contDiffAt.div (hr x) (radius_pos hx.1).ne'
  have hq (x : Vec) (hx : x ∈ patch) : ContDiffAt ℝ ∞ (fun y => (polar y).q) x :=
    (coord 2).contDiff.contDiffAt.neg.div (hr x) (radius_pos hx.1).ne'
  exact ⟨fun x hx => mk_regular ((hq x hx).div_const 2) ((hp x hx).neg.div_const 2),
    fun x hx => mk_regular ((hq x hx).neg.div_const 2) ((hp x hx).neg.div_const 2)⟩

theorem ClassicalAt.entry_reg (h : ClassicalAt M E n x) (i : Entry) :
    ContDiffAt ℝ n (connectionField M E i) x := by
  have hg : ContDiffAt ℝ (↑n+1) M.g x :=
    h.metric.of_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega))
  have he (j : Slot) : ContDiffAt ℝ (↑n+1) (E j) x :=
    (h.tetrad j).of_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega))
  have hr := rot_regular h.here.inside hg he
  have ha (j : Slot) : ContDiffAt ℝ n (fun y => (Spin.coeff M E y (E j y)).A) x :=
    mk_regular ((((hr j 0 1).neg.div_const 2)).div_const 2) ((hr j 2 3).neg.div_const 2)
  have hb (j : Slot) : ContDiffAt ℝ n (fun y => (Spin.coeff M E y (E j y)).B) x :=
    mk_regular ((hr j 0 2).div_const 2) ((hr j 0 3).div_const 2)
  have hc (j : Slot) : ContDiffAt ℝ n (fun y => (Spin.coeff M E y (E j y)).C) x :=
    mk_regular ((hr j 1 2).div_const 2) ((hr j 1 3).neg.div_const 2)
  have hi : ContDiffAt ℝ n (fun _ : Vec => Complex.I) x := contDiffAt_const
  have hρ : ContDiffAt ℝ n rho x := (rho_coeff x h.inside).of_le (by simp)
  cases i
  · exact ha 1
  · exact hb 1
  · exact hc 1
  · exact ((ha 2).add (hi.mul (ha 3))).sub ((polar_coeff.1 x h.inside).of_le (by simp))
  · exact Bm_regular h.here.inside hg he
  · exact ((hc 2).add (hi.mul (hc 3))).sub hρ
  · exact ((ha 2).sub (hi.mul (ha 3))).sub ((polar_coeff.2 x h.inside).of_le (by simp))
  · exact ((hb 2).sub (hi.mul (hb 3))).add hρ
  · exact Cbar_regular h.here.inside hg he

theorem geometrySum_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    0 ≤ geometrySum n M E x :=
  add_nonneg (Defect.velocitySum_nonneg ..) (Finset.sum_nonneg fun _ _ => sumSq_nonneg ..)

theorem geometrySum_ge (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) (i : Entry) :
    sumSq n (scaledField M E i) x ≤ geometrySum n M E x :=
  le_add_of_nonneg_of_le (Defect.velocitySum_nonneg ..)
    (Finset.single_le_sum (f:=fun j => sumSq n (scaledField M E j) x)
      (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ i))

theorem geometrySum_mono (hk : k ≤ n) (M : Lorentz) (E : Tetrad) (x : Vec) :
    geometrySum k M E x ≤ geometrySum n M E x :=
  add_le_add (Finset.sum_le_sum (fun _ _ => sumSq_mono hk _ _))
    (Finset.sum_le_sum (fun _ _ => sumSq_mono hk _ _))

theorem curvatureSum_nonneg (n : ℕ) (Y : Vec → Pack) (hx : Annular x) :
    0 ≤ curvatureSum n Y x := (fieldSum_nonneg _ _ hx).trans (fieldSum_le n Y hx)

theorem curvatureSum_ge (n : ℕ) (Y : Vec → Pack) (hx : Annular x) (i : Fin 5) :
    curvatureWeight (x 0/x 1) i.val * sumSq n (fun y => Y y i) x ≤ curvatureSum n Y x := by
  rw [← curvature_total]
  exact Finset.single_le_sum
    (f:=fun j : Fin 5 => curvatureWeight (x 0/x 1) j.val * sumSq n (fun y => Y y j) x)
    (fun _ _ => mul_nonneg ((curvature_allowed hx.band).nonneg _) (sumSq_nonneg ..))
    (Finset.mem_univ i)

end Vacuum.Geometry.Spin.Spherical.Calc
