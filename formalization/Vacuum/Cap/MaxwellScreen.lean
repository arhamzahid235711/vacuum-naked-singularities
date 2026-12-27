module

public import Vacuum.Geometry.ConformalJet

/-!
# Maxwell stress in the radial null frame

The multiplier is α N + β L, the future sign is minus the raised
stress, and the null normalization is g(N,L)=−2. A six-entry real
array lists the values on NL, Ne₁, Ne₂, Le₁, Le₂, e₁e₂.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Observer

open Geometry Spin

abbrev Six := Blade → ℝ

def slots (M : Lorentz) (E : Tetrad) (x : Vec) (A : Operator) : Six :=
  fun i => M.form x A (E (fstSlot i) x) (E (sndSlot i) x)

def stress (α β : ℝ) (b : Six) : Slot → ℝ :=
  ![α*(b 1^2 + b 2^2) + β*(b 0^2/4 + b 5^2),
    α*(b 0^2/4 + b 5^2) + β*(b 3^2 + b 4^2),
    α*(b 0*b 1/2 + b 2*b 5) + β*(-b 0*b 3/2 + b 4*b 5),
    α*(b 0*b 2/2 - b 1*b 5) + β*(-b 0*b 4/2 - b 3*b 5)]

def radial (E : Tetrad) (x : Vec) (α β : ℝ) :=
  α • E 0 x + β • E 1 x

variable {M : Lorentz} {E : Tetrad} {x : Vec} {A : Operator}
    (h : NullAt M E x) (ha : M.Skew x A)
include h ha

def atSlots (b : Six) (i j : Slot) := (Spin.code i j).1 * b (Spin.code i j).2

theorem row (i j : Slot) :
    M.g x (A (E i x)) (E j x) = atSlots (slots M E x A) i j := by
  have hf (u v : Vec) : M.g x (A u) v = -M.g x (A v) u := ha.flip h.inside _ _
  fin_cases i <;> fin_cases j <;>
    simp [atSlots,slots,Lorentz.form,fstSlot,sndSlot,Spin.code,ha.diag h.inside] <;>
    apply hf

def quadratic (b : Six) (i j : Slot) :=
  -atSlots b i 0 * atSlots b j 1 / 2 - atSlots b i 1 * atSlots b j 0 / 2 +
    (atSlots b i 2 * atSlots b j 2 + atSlots b i 3 * atSlots b j 3)

theorem project (i j : Slot) :
    M.g x (A (E i x)) (A (E j x)) = quadratic (slots M E x A) i j := by
  rw [h.screen.pair_orthonormal h.partner h.unit]
  simp [screenVectors,row h ha,quadratic]

theorem trace :
    operatorTrace (A.comp A) =
      (slots M E x A 0)^2/2 + 2*(slots M E x A 1 * slots M E x A 3 +
        slots M E x A 2 * slots M E x A 4 - (slots M E x A 5)^2) := by
  rw [h.screen.trace_square h.partner ha,h.unit]
  simp [Fin.sum_univ_two,screenVectors,project h ha,quadratic,atSlots,Spin.code]
  ring

theorem stress_frame (α β : ℝ) (i : Slot) :
    M.stress x A (radial E x α β) (E i x) = stress α β (slots M E x A) i := by
  unfold Lorentz.stress radial
  rw [trace h ha]
  simp only [map_add,map_smul,smul_apply,add_apply,
    smul_eq_mul,h.gram,project h ha]
  fin_cases i <;> simp [stress,quadratic,atSlots,Spin.code,normalGram] <;> ring_nf
  simp

theorem future_frame (α β : ℝ) (i : Slot) :
    M.g x (Lorentz.stressCurrent A (radial E x α β)) (E i x) =
      -stress α β (slots M E x A) i := by
  rw [ha.current_pair,stress_frame h ha]

end Vacuum.Cap.Observer
