module

public import Vacuum.Fixed.EdgeRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The covariant Hessian in the old edge chart

The coordinate frame has three directions u, e and f for the
old radial coordinate U, the height and the azimuth. The metric
compatibility data below are first derivatives of the indicated
Gram entries. The last three fields prescribe the old outgoing
trace, torsion and non-affinity.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed.Meridian.Edge

abbrev Param := Fin 3 → ℝ
abbrev Hessian := Param →L[ℝ] Param →L[ℝ] Vec

def u : Param := Pi.single 0 1
def e : Param := Pi.single 1 1
def f : Param := Pi.single 2 1

namespace Site
variable (b : Site)

def l : Param := u + (b.P/b.r) • e + (b.Z/b.r) • f
def v : Param := e - (b.r*b.p) • u
def w : Param := e + b.z • b.l

def α := b.data.φ₁ + b.t / R b.t
def β := b.data.φ₁ - b.t / R b.t
def bend := -(b.r*(b.p₁+b.p^2))

theorem graph : b.v = b.h • b.w + b.tiltZ • f := by
  have hr := b.positive
  have hh := b.posh
  have he : b.h = 1+b.P*b.p := rfl
  have hz : b.h*b.z = -(b.r*b.p) := by
    change b.h*(-b.r*(b.p/b.h)) = _
    field_simp
  have hp : b.r*b.p*(b.P/b.r) = b.P*b.p := by field_simp
  have hq : b.r*b.p*(b.Z/b.r) = b.p*b.Z := by field_simp
  rw [v,w,smul_add,smul_smul,hz,he,add_smul,one_smul,l,tiltZ]
  rw [neg_smul,smul_add,smul_add,smul_smul,smul_smul,hp,hq]
  module

theorem Y_eq : b.Y = -1 + b.P₁+b.P*b.α := by
  have ht := b.posR
  unfold Y P₁ P α Data.Y Data.P
  field_simp
  ring

theorem other_eq : b.μ-b.Y = -1 + b.P*b.β := by
  have ht := b.posR
  unfold μ Y P β Data.μ Data.D Data.Y Data.P
  field_simp
  ring

end Site

structure OldJet (b : Site) (H : Hessian) : Prop where
  sym : ∀ a c, H a c = H c a
  EE₁ : b.g b.E (H e e) = b.M*b.α
  FF₁ : b.g b.F (H e f) = b.N*b.β
  EF₂ : b.g b.E (H f f) + b.g b.F (H f e) = 0
  EE₀ : b.g b.E (H b.l e) = b.M*(-1+b.P*b.α)/b.r
  FF₀ : b.g b.F (H b.l f) = b.N*(-1+b.P*b.β)/b.r
  GE₁ : b.g b.G (H e e) + b.g b.E (H e b.l) + b.M*(b.P₁/b.r) = 0
  GF₂ : b.g b.G (H f f) + b.g b.F (H f b.l) = 0
  GG₁ : b.g b.G (H e b.l) = 0
  expansion : b.g b.L (H e e)/b.M + b.g b.L (H f f)/b.N = -b.data.C/b.r
  torsion : b.g b.L (H e b.l) = -2*b.data.y
  acceleration : H b.l b.l +
    (b.P*(1+b.P₁)/b.r^2) • b.E + ((b.Z+b.P*b.Z₁)/b.r^2) • b.F =
      (-2*b.data.κ/b.r) • b.G

end Vacuum.Fixed.Meridian.Edge
