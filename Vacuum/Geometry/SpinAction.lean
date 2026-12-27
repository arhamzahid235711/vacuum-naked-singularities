module

public import Vacuum.Geometry.SpinPrincipal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The infinitesimal Lorentz action on the five complex Weyl components.
The sign of each connection coefficient follows from the real null frame.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

/-- Independent entries of a single null-frame connection matrix. -/
structure Coefficients where
  h : ℝ
  n₁ : ℝ
  n₂ : ℝ
  l₁ : ℝ
  l₂ : ℝ
  p : ℝ

namespace Coefficients

/-- Row i gives the four coefficients of ∇ₓ eᵢ for a fixed real X. -/
def matrix (c : Coefficients) : Slot → Slot → ℝ :=
  ![![c.h,0,c.n₁,c.n₂],![0,-c.h,c.l₁,c.l₂],
    ![c.l₁/2,c.n₁/2,0,c.p],![c.l₂/2,c.n₂/2,-c.p,0]]

def A (c : Coefficients) : ℂ := ⟨c.h/2,-c.p/2⟩
def B (c : Coefficients) : ℂ := ⟨c.n₁/2,c.n₂/2⟩
def C (c : Coefficients) : ℂ := ⟨c.l₁/2,-c.l₂/2⟩

def act (c : Coefficients) (R : Tensor) : Tensor := fun i j k l =>
  (∑ d, c.matrix i d * R d j k l) + (∑ d, c.matrix j d * R i d k l) +
  (∑ d, c.matrix k d * R i j d l) + (∑ d, c.matrix l d * R i j k d)

end Coefficients

def next (W : Pack) : Pack := ![W 1,W 2,W 3,W 4,0]
def prev (W : Pack) : Pack := ![0,W 0,W 1,W 2,W 3]

/-- The term Tₓ,ₕ of MS-2a, with zero outside the five components. -/
def term (A B C : ℂ) (W : Pack) (h : Fin 5) : ℂ :=
  (4 - 2 * (h.val:ℂ)) * A * W h + (4 - (h.val:ℂ)) * B * next W h +
    (h.val:ℂ) * C * prev W h

theorem read_add (R S : Tensor) : read (R + S) = read R + read S := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [read,blade] <;> ring

namespace Coefficients

theorem written_action (c : Coefficients) (W : Pack) :
    read (c.act (write W)) = term c.A c.B c.C W := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [read,blade,fstSlot,sndSlot,act,Fin.sum_univ_four,matrix,write,code,table,
      term,A,B,C,next,prev,Complex.mul_re,Complex.mul_im] <;> ring

theorem action (c : Coefficients) {R : Tensor} (h : Weyl R) :
    read (c.act R) = term c.A c.B c.C (read R) := by
  conv_lhs => rw [h.reconstruct]
  exact c.written_action _

end Coefficients
end Vacuum.Geometry.Spin
