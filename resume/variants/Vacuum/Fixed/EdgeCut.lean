module

public import Vacuum.Fixed.EdgeNormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two product bases on the homogeneous edge

At a fixed interior height t the original angular fields are E
and F. The radial vector at fixed original angles is ∂U. The
new height tangent is taken at fixed returned scale ρ. No axial
shift is discarded in the change of basis.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Meridian.Edge

structure Site extends Frame where
  data : Data
  t : ℝ
  r : ℝ
  d : ℝ
  p : ℝ
  p₁ : ℝ
  Z : ℝ
  Z₁ : ℝ
  inside : |t| < 1
  positive : 0 < r
  tilt : 0 < data.h t p
  meridian : M = r^2*exp (2*data.φ)/R t
  azimuth : N = r^2*exp (2*data.φ)*R t

namespace Site
variable (b : Site)

def h := b.data.h b.t b.p
def K := b.data.K b.t b.p
def K₁ := b.data.K₁ b.t b.p b.p₁
def P := b.data.P b.t
def P₁ := b.data.P₁ b.t
def Y := b.data.Y b.t
def μ := b.data.μ b.t
def ρ := b.r * exp (-b.d)
def j := exp b.d / b.h
def z := -b.r*b.K
def tiltZ := b.p*b.Z

theorem posR : 0 < R b.t := by
  unfold R
  obtain ⟨hl,hr⟩ := abs_lt.mp b.inside
  nlinarith

theorem posh : 0 < b.h := b.tilt

theorem posj : 0 < b.j := div_pos (exp_pos _) b.posh

theorem posρ : 0 < b.ρ := mul_pos b.positive (exp_pos _)

theorem coord : b.r^2 / b.M = exp (-2*b.data.φ)*R b.t := by
  rw [b.meridian,neg_mul,exp_neg]
  have hr := b.positive
  have ht := b.posR
  field_simp

theorem scale : b.ρ/b.j = b.r*exp (-2*b.d)*b.h := by
  rw [ρ,j,show -2*b.d = -b.d + -b.d by ring,exp_add,exp_neg]
  have hh := b.posh
  field_simp

/-- Old vector ∂U at fixed angular labels. -/
def radial : Vec := b.G - (b.P/b.r) • b.E - (b.Z/b.r) • b.F

/-- New angular tangent at constant ρ. -/
def tangent : Vec := b.E - (b.r*b.p) • b.radial

def incoming : Vec := b.j • b.G

def normal : Vec := b.j⁻¹ • b.outgoing b.z

theorem tangent_eq : b.tangent = b.h • b.W b.z + b.tiltZ • b.F := by
  have hr := b.positive
  have hh := b.posh
  have he : b.h = 1+b.P*b.p := rfl
  have hz : b.h*b.z = -(b.r*b.p) := by
    change b.h*(-b.r*(b.p/b.h)) = _
    field_simp
  have hp : b.r*b.p*(b.P/b.r) = b.P*b.p := by field_simp
  have hq : b.r*b.p*(b.Z/b.r) = b.p*b.Z := by field_simp
  rw [tangent,radial,Frame.W,smul_add,smul_smul,hz,he,add_smul,one_smul,
    smul_sub,smul_sub,smul_smul,smul_smul,hp,hq,tiltZ]
  module

theorem generator : b.incoming - exp b.d • b.radial =
    (b.j*b.P/b.r) • b.tangent + (b.j*b.Z/b.r) • b.F := by
  have hr := b.positive
  have hh := b.posh
  have he : b.j*b.P/b.r*(b.r*b.p) = exp b.d - b.j := by
    rw [j,show b.h = 1 + b.P*b.p by rfl] at *
    field_simp
    ring
  have hp : b.j*(b.P/b.r) = b.j*b.P/b.r := by ring
  have hq : b.j*(b.Z/b.r) = b.j*b.Z/b.r := by ring
  rw [tangent,smul_sub,smul_smul,he,sub_smul,incoming,radial]
  simp only [smul_sub,smul_smul,hp,hq]
  module

end Site
end Vacuum.Fixed.Meridian.Edge
