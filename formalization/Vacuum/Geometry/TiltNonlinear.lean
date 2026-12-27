module

public import Vacuum.Geometry.TiltPolynomial
public import Vacuum.Geometry.RoundBaseCost
import Mathlib.Tactic.Ring

/-!
Quadratic estimate for the full nonlinear reference term. The
smallness threshold only controls the original f,z data and one
more angular derivative of f.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc Complex Set Filter
open scoped Topology

theorem Calc.Rated.pull {Q R : Type*} {k : ℕ} {loc : Q → Vec}
    {f : Q → Scalar} {a : Q → ℝ} (h : Rated loc k f a) (w : R → Q) :
    Rated (fun r => loc (w r)) k (fun r => f (w r)) (fun r => a (w r)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨fun r => h.regular (w r),fun r => h.nonneg (w r),C,hC,fun r => hb (w r)⟩

namespace Round

variable {K : Set Vec} {n : ℕ}

namespace TiltSample

theorem nonlinear (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated x n (fun s : TiltSample n K => tiltNonlinear s.f s.z)
      (fun s => size n s * size (low n) s) := by
  have h := gap n hc hk
  have hb := boost n hc hk
  have hr := c_fit n hc hk
  have hd := grad_fit n hc hk
  have h₁ := (hb.nonlinear h).top
  have h₂ := (((hr.nonlinear h).top.smooth rho_coeff hc hk mem).scale 2)
  have h₃ := ((hr.combine h small).nonlinear h).top
  have h₄ := (h.nonlinear hd).top.smooth rawA_coeff hc hk mem
  exact ((h₁.sub h₂).add h₃).add h₄

end TiltSample

theorem tilt_nonlinear (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {x : Vec} {f : Vec → ℝ} {z : Slopes}, x ∈ K →
      ContDiffAt ℝ (↑(n+1:ℕ)) f x → ContDiffAt ℝ n (slope z) x → 0 < shifted f x →
      tiltSize (low n) f z x ≤ η →
      sumSq n (tiltNonlinear f z) x ≤ C * (tiltSize n f z x * tiltSize (low n) f z x) := by
  obtain ⟨η,hη,h1,hs⟩ := tilt_threshold n hc hk
  obtain ⟨C,hC,he⟩ := (TiltSample.nonlinear n hc hk).bound
  exact ⟨η,C,hη,hC,fun hx hf hz hp hl =>
    he ⟨_,hx,_,_,hf,hz,hp,hl.trans h1,hs hx hf hl⟩⟩

structure SourcePoint (n : ℕ) (K : Set Vec) extends TiltSample n K where
  M : Lorentz
  E : Tetrad
  classical : ClassicalAt M E n x
  geometric : geometrySum (low n) M E x ≤ 1
  steady : ∀ᶠ y in 𝓝 x, Steady f z y

def linearSize (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  sumSq n (deltaBoost M E f z) x + sumSq n (deltaCoord E f z 0) x

def sourceSize (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  incomingCost n M E x + linearSize n M E f z x + tiltSize n f z x * tiltSize (low n) f z x

namespace SourcePoint

def site (s : SourcePoint n K) : Site n := ⟨s.M,s.E,s.x,s.classical,s.geometric⟩

def loc (s : SourcePoint n K) := s.x

def linear (s : SourcePoint n K) := linearSize n s.M s.E s.f s.z s.x

def price (s : SourcePoint n K) := sourceSize n s.M s.E s.f s.z s.x

theorem linear_nonneg (s : SourcePoint n K) : 0 ≤ s.linear :=
  add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)

theorem core_nonneg (s : SourcePoint n K) : 0 ≤ incomingCost n s.M s.E s.x :=
  (s.site.curv_nonneg _).trans (s.site.drift_curv
    (fun s => s.connection .Bbar) (fun s => Bm s.M s.E))

theorem nonlinear_nonneg (s : SourcePoint n K) :
    0 ≤ tiltSize n s.f s.z s.x * tiltSize (low n) s.f s.z s.x :=
  mul_nonneg (tiltSize_nonneg ..) (tiltSize_nonneg ..)

end SourcePoint
end Round
end Vacuum.Geometry.Spin.Spherical
