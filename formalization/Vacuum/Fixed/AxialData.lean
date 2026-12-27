module

public import Vacuum.Fixed.MomentBands
public import Vacuum.Fixed.Continuity
import Mathlib.Tactic.Ring

/-!
# Formula (14) and the two physical projections

The recording conditions state how the weighted arrays encode
fields. They impose no equality with the target. The conclusion
matches the curls of the full pulled-back field at all requested
degrees. No equation constrains their degree zero coefficients.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal

/-- The fixed smooth target, including its amplitude. -/
structure Target (k : ℕ) (a : Coeff) (u : Twist) : Prop where
  regular : u.Regular
  odd : u.Odd
  curl : Represents (k+2) (addMeanZero a) u.A

/-- The conformal chart, relabelling and input at one trial. -/
structure Angles where
  g : Profile
  z : Twist
  r : Relabel
  p : Drift

namespace Angles

variable (y : Angles)

def sky := y.r.sky y.g
def field := y.r.field y.z y.p
def first := y.g.A y.z ∘ y.r.F
def second := y.g.B y.z ∘ y.r.F

/-- The input azimuthal field is recorded by its round curl in
conformal labels. Both output arrays use marked labels. -/
structure Recorded (k : ℕ) (v : Coeff) (T : Charts) : Prop where
  twist : Target k v y.z
  scalar : y.g.Regular
  even : y.g.Even
  change : y.r.Regular
  equivariant : y.r.Equivariant
  drift : y.p.Regular
  A : Represents k (T.markedA v) y.first
  B : Represents k (T.markedB v) y.second

/-- The actual equations in the directions of the vertex. -/
def Marked (l : ℕ) (u : Twist) :=
  ∃ f g, y.sky.Curls y.field f g ∧ LowEq l f u.A ∧ HighEq l g u.B

namespace Recorded
variable {y : Angles} {k : ℕ} {T : Charts} {u : Twist} {a v : Coeff}
  (h : y.Recorded k v T)
include h

theorem physical : y.sky.Curls y.field y.first y.second :=
  h.change.curls h.scalar h.twist.regular h.drift

theorem invariant : Invariant y.first ∧ Invariant y.second :=
  h.change.even h.scalar h.twist.regular h.equivariant h.even h.twist.odd

theorem twist_representation : VectorRepresents (k+3) (fromCurl v) y.z.b :=
  h.twist.regular.fromCurl_iff.mp h.twist.curl

theorem prescriptions (l : ℕ) (hu : Target k a u) :
    T.Prescribed (l/2) a v ↔ y.Marked l u := by
  have ha := roundA_represents hu.curl
  have hb := hu.regular.roundB_represents hu.curl
  obtain ⟨eu,ev⟩ := hu.regular.even hu.odd
  obtain ⟨ex,ey⟩ := h.invariant
  rw [Charts.Prescribed,← project_roundA]
  constructor
  · intro hp
    exact ⟨y.first,y.second,h.physical,(low_iff l h.A ha ex eu).mp hp.1,
      (high_iff l h.B hb ey ev).mp hp.2⟩
  rintro ⟨f,g,hg,hf,hg'⟩
  obtain ⟨fe,ge⟩ := h.physical.unique hg
  exact ⟨(low_iff l (h.A.congr fe) ha (ex.congr fe) eu).mpr hf,
    (high_iff l (h.B.congr ge) hb (ey.congr ge) ev).mpr hg'⟩

/-- The auxiliary scalar L and the enlarged system introduce no
extra constraint, even on the transported mean. -/
theorem rows (l : ℕ) (hu : Target k a u) :
    (∃ L : Band (l/2+1), T.rows (v,L) = T.rhs (l/2) a) ↔ y.Marked l u :=
  (T.rows_iff v a).trans (h.prescriptions l hu)

/-- In the separate conformal prescription the entire invariant
azimuthal field equals the target. -/
theorem conformal (hu : Target k v u) : EqOn y.z.b u.b heights :=
  twist_unique h.twist.regular hu.regular h.twist.odd hu.odd h.twist.curl hu.curl

end Recorded
end Angles
end Vacuum.Fixed.Zonal
