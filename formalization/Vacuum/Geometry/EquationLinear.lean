module

public import Vacuum.Geometry.ConormalRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Linearity of the lifted first-order equations, and corresponding
closure rules for the weighted expansions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

namespace Lie

theorem primed_add (A : Mat) (R S : Rows) : primed A (R+S) = primed A R + primed A S := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [primed,cubic,higher,lower] <;> ring

theorem primed_sub (A : Mat) (R S : Rows) : primed A (R-S) = primed A R - primed A S := by
  rw [eq_sub_iff_add_eq,← primed_add,sub_add_cancel]

variable {R S : Vec → Rows} {x : Vec}

theorem Generator.rows_add (G : Generator) (hr : DifferentiableAt ℝ R x)
    (hs : DifferentiableAt ℝ S x) :
    G.rows (fun y => R y + S y) x = G.rows R x + G.rows S x := by
  rw [rows,rows,rows,D_add _ hr hs,primed_add,smul_add]
  abel

theorem Generator.rows_sub (G : Generator) (hr : DifferentiableAt ℝ R x)
    (hs : DifferentiableAt ℝ S x) :
    G.rows (fun y => R y - S y) x = G.rows R x - G.rows S x := by
  rw [rows,rows,rows,D_sub _ hr hs,primed_sub,smul_sub]
  abel

end Lie

namespace Spherical.Calc

variable {Q : Type*} {B : Scale Q} {n : ℕ} {R S : Q → Vec → Lie.Rows}

theorem RowsBound.zero : RowsBound B n (fun _ _ => 0) :=
  ⟨⟨fun _ => Span.zero⟩,⟨fun _ => Span.zero⟩⟩

theorem RowsBound.add (hr : RowsBound B n R) (hs : RowsBound B n S) :
    RowsBound B n (fun q x => R q x + S q x) :=
  ⟨⟨fun i => (hr.left.get i).add (hs.left.get i)⟩,
    ⟨fun i => (hr.right.get i).add (hs.right.get i)⟩⟩

theorem RowsBound.sub (hr : RowsBound B n R) (hs : RowsBound B n S) :
    RowsBound B n (fun q x => R q x - S q x) :=
  ⟨⟨fun i => (hr.left.get i).sub (hs.left.get i)⟩,
    ⟨fun i => (hr.right.get i).sub (hs.right.get i)⟩⟩

theorem RowsBound.eq (hr : RowsBound B n R)
    (he : ∀ q x, x ∈ patch → B.test n q x → R q x = S q x) :
    RowsBound B n S := by
  constructor <;> constructor <;> intro i
  · exact (hr.left.get i).eq fun q x hx h => by rw [he q x hx h]
  · exact (hr.right.get i).eq fun q x hx h => by rw [he q x hx h]

theorem RowsBound.persist (hr : RowsBound B n R) : RowsBound B (n+1) R :=
  ⟨⟨fun i => Level.persist (hr.left.get i)⟩,
   ⟨fun i => Level.persist (hr.right.get i)⟩⟩

end Spherical.Calc
end Vacuum.Geometry.Spin
