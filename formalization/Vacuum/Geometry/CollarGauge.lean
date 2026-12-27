module

public import Vacuum.Geometry.CollarComposition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! The geometric overlap with the original, untilted geodesic collar.
The recorded matching condition is a metric isometry with the actual
shift and null rotation. It contains no transformed curvature bounds. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

def shiftMap (f : Vec → ℝ) (x : Vec) := x + f x • axis 0

def mix (z : Slopes) (i a : Slot) (x : Vec) : ℝ :=
  if i=0 then axis 0 a else
  if i=1 then axis 1 a + 2*z 2 x*axis 2 a + 2*z 3 x*axis 3 a +
    (z 2 x*z 2 x + z 3 x*z 3 x)*axis 0 a
  else axis i a + z i x*axis 0 a

def liftedFrame (Y : Tetrad) (f : Vec → ℝ) (z : Slopes) (i : Slot) (x : Vec) :=
  ∑ a, mix z i a x • Y a (shiftMap f x)

structure TiltedAt (M N : Lorentz) (E Y : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) : Prop where
  iso : M.IsometryAt N (shiftMap f) x
  frame : ∀ᶠ y in 𝓝 x, ∀ i, D (E i y) (shiftMap f) y = liftedFrame Y f z i y

structure CollarPoint (n : ℕ) where
  M : Lorentz
  E : Tetrad
  N : Lorentz
  Y : Tetrad
  f : Vec → ℝ
  z : Slopes
  x : Vec
  e : ℝ
  δ : ℝ
  small : e ≤ 1
  near : Collar n N Y δ e
  here : x ∈ RatioBand.full
  raw : shiftMap f x ∈ collar δ
  optical : OpticalAt M E x
  overlap : TiltedAt M N E Y f z x
  tilt : TiltFrame (n+1) f z x
  low_tilt : tiltSize (low n) f z x ≤ 1

variable {P : Type*} {n k : ℕ} {s : Ledger P n} {F G : P → Scalar}

theorem Tame.background (h : Close s.toTable k F G) (hb : ∀ p, s.x p ∈ broad) :
    Tame s k 0 false F := by
  refine ⟨h.first,?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := (h.word hb w (m:=0) (by simpa)).here
  refine ⟨A^2,by positivity,fun p => ?_⟩
  rw [normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (ha p).1 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (s.rate_size false _ p))

namespace CollarPoint

def rawTrial (p : CollarPoint n) : Trial (n+3) :=
  ⟨p.N,p.Y,shiftMap p.f p.x,collar p.δ,p.e,p.small,p.raw,
    collar_broad p.near.narrow p.raw,p.near.toNear⟩

def ledger (n : ℕ) : Ledger (CollarPoint n) n where
  x := CollarPoint.x
  e := CollarPoint.e
  pos p := p.near.nonneg
  small := CollarPoint.small
  high p := 1+tiltSize n p.f p.z p.x
  large _ := le_add_of_nonneg_right (tiltSize_nonneg ..)

abbrev Raw (p : CollarPoint n) : Vec := shiftMap p.f p.x

theorem mem (p : CollarPoint n) : p.x ∈ broad := strip_broad (by norm_num) le_rfl p.here

theorem input {F : CollarPoint n → Scalar} (hr : ∀ p, ContDiffAt ℝ n (F p) p.x)
    (hh : ∀ p k, sumSq k (F p) p.x ≤ tiltSize k p.f p.z p.x) :
    Tame (ledger n) n 0 false F := by
  refine ⟨hr,?_⟩
  intro w hw
  refine ⟨1,zero_le_one,fun p => ?_⟩
  rw [one_mul,Ledger.rate,show (ledger n).size false p = 1 from rfl,one_mul,Ledger.unit,
    Nat.add_zero]
  split_ifs with h
  · exact (sumSq_ge h _ _).trans ((hh p _).trans p.low_tilt)
  exact (sumSq_ge hw _ _).trans ((hh p _).trans (le_add_of_nonneg_left zero_le_one))

theorem shift (n : ℕ) : Tame (ledger n) n 0 false (fun p => liftReal p.f) :=
  input (fun p => p.tilt.lifted.of_le (Nat.cast_le.mpr (by omega)))
    (fun p k => tiltSize_input k p.f p.z p.x)

theorem tilt_bound (n : ℕ) : Tame (ledger n) n 0 false (fun p => Round.slope p.z) :=
  input (fun p => p.tilt.slope_reg.of_le (Nat.cast_le.mpr (by omega)))
    (fun _ _ => le_add_of_nonneg_left (add_nonneg (sumSq_nonneg ..) (angularSum_nonneg ..)))

theorem slope_bound (n : ℕ) {i : Slot} (hi : Horizontal i) :
    Tame (ledger n) n 0 false (fun p => liftReal (p.z i)) := by
  rcases hi with rfl|rfl
  · exact (tilt_bound n).linear (ofRealCLM.comp reCLM)
  exact (tilt_bound n).linear (ofRealCLM.comp imCLM)

theorem coord_bound (n : ℕ) (i : Slot) :
    Tame (ledger n) n 0 false (fun _ x => ↑(x i)) :=
  Tame.background (fixed broad_compact mem (fun x _ =>
    ofRealCLM.contDiff.contDiffAt.comp x (coord i).contDiff.contDiffAt)) mem

theorem substitution (n : ℕ) :
    Substitution (ledger n) Raw n (fun p => shiftMap p.f) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro p
    exact contDiffAt_id.add ((p.tilt.shift.of_le (Nat.cast_le.mpr (by omega))).smul
      contDiffAt_const)
  intro i
  have hh := (coord_bound n i).add
    ((shift n).mul (Tame.const _ n 0 (↑(axis 0 i))) (by omega))
  simp only [shiftMap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul]
  exact hh

end CollarPoint
end Vacuum.Geometry.Spin.Spherical.Launch
