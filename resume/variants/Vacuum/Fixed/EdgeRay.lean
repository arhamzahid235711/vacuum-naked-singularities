module

public import Vacuum.Fixed.EdgeMark
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation of the affine pairing in a ray variation

The two independent variables are the emission label ρ and
the marked affine parameter s. Derivatives in the interior
are ordinary coordinate derivatives. The two endpoint traces
need only be continuous along the one ray being considered.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Meridian.Edge

abbrev Connection := Vec →L[ℝ] Vec →L[ℝ] Vec

structure Ray where
  scale : ℝ
  finish : ℝ
  g : ℝ → ℝ → Form
  v : ℝ → ℝ → Vec
  a : ℝ → Vec
  Γ : ℝ → Connection

namespace Ray
variable (r : Ray)

def metric (s : ℝ) := r.g r.scale s
def velocity (s : ℝ) := r.v r.scale s
def pairing (s : ℝ) := r.metric s (r.velocity s) (r.a s)
def vg (s : ℝ) (u : ℝ) := r.g u s
def vv (s : ℝ) (u : ℝ) := r.v u s

/-- Along a smooth family these are metric compatibility in the
two parameter directions, the affine geodesic equation, equality
of the two mixed partials, and nullity of the neighboring rays. -/
structure Interior (s : ℝ) : Prop where
  sym : ∀ u v, r.metric s u v = r.metric s v u
  torsion : ∀ u v, r.Γ s u v = r.Γ s v u
  diff : DifferentiableAt ℝ r.metric s
  varying : DifferentiableAt ℝ (r.vg s) r.scale
  varyingV : DifferentiableAt ℝ (r.vv s) r.scale
  affine : HasDerivAt r.velocity (-r.Γ s (r.velocity s) (r.velocity s)) s
  mixed : HasDerivAt r.a (deriv (r.vv s) r.scale) s
  metric₁ : ∀ u v, deriv r.metric s u v =
    r.metric s (r.Γ s (r.velocity s) u) v + r.metric s u (r.Γ s (r.velocity s) v)
  metric₂ : ∀ u v, deriv (r.vg s) r.scale u v =
    r.metric s (r.Γ s (r.a s) u) v + r.metric s u (r.Γ s (r.a s) v)
  null : ∀ᶠ u in 𝓝 r.scale, r.vg s u (r.vv s u) (r.vv s u) = 0

structure Launched : Prop where
  positive : 0 < r.finish
  metric : ContinuousOn r.metric (Icc 0 r.finish)
  velocity : ContinuousOn r.velocity (Icc 0 r.finish)
  variation : ContinuousOn r.a (Icc 0 r.finish)
  interior : ∀ s ∈ Ioo 0 r.finish, r.Interior s
  vertex : ∃ T X : Vec, r.metric 0 T T = -1 ∧ r.metric 0 X T = 0 ∧
    r.metric 0 X X = 1 ∧ r.velocity 0 = T+X ∧ r.a 0 = (-2:ℝ) • T

variable {r} {s : ℝ}

theorem Interior.constraint (h : r.Interior s) :
    r.metric s (r.velocity s) (r.Γ s (r.velocity s) (r.a s)) +
    r.metric s (r.velocity s) (deriv (r.vv s) r.scale) = 0 := by
  have hu := h.varyingV.hasDerivAt
  have he := (h.varying.hasDerivAt.clm_apply hu).clm_apply hu
  have hz := he.unique ((hasDerivAt_const r.scale (0:ℝ)).congr_of_eventuallyEq h.null)
  change deriv (r.vg s) r.scale (r.velocity s) (r.velocity s) +
    r.metric s (deriv (r.vv s) r.scale) (r.velocity s) +
    r.metric s (r.velocity s) (deriv (r.vv s) r.scale) = 0 at hz
  rw [h.metric₂,h.torsion (r.a s),h.sym (r.Γ _ _ _),h.sym (deriv _ _)] at hz
  linarith

theorem Interior.derivative (h : r.Interior s) : HasDerivAt r.pairing 0 s := by
  have he := (h.diff.hasDerivAt.clm_apply h.affine).clm_apply h.mixed
  have hh : (deriv r.metric s (r.velocity s) + r.metric s
      (-r.Γ s (r.velocity s) (r.velocity s))) (r.a s) +
      r.metric s (r.velocity s) (deriv (r.vv s) r.scale) = 0 := by
    simp [h.metric₁]
    linarith only [h.constraint]
  rw [hh] at he
  exact he

theorem Launched.pair (h : r.Launched) : r.pairing r.finish = 2 := by
  have hc : ContinuousOn r.pairing (Icc 0 r.finish) :=
    (h.metric.clm_apply h.velocity).clm_apply h.variation
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope r.pairing (fun _ => 0)
    h.positive hc (fun t ht => (h.interior _ ht).derivative)
  have he := (div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr h.positive.ne')
  obtain ⟨T,X,hT,hX,_,hv,ha⟩ := h.vertex
  rw [sub_eq_zero.mp he,pairing,hv,ha]
  norm_num [hT,hX]

theorem Launched.normal {b : Site} (h : r.Launched) (hg : b.g = r.metric r.finish)
    (he : Endpoint b (r.velocity r.finish) (r.a r.finish)) : r.velocity r.finish = b.normal :=
  he.normal (by rw [hg]; exact h.pair)

end Ray
end Vacuum.Fixed.Meridian.Edge
