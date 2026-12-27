module

public import Vacuum.Fixed.MarkedMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivariant change from marked directions to the conformal cut

The map has height F and azimuth a + u(t). Write j = F' and
s = u'. The meridional component P of the pulled-back field is
arbitrary. For an original meridional component W it is W(F)/j.
The azimuthal component is b(F) − s P. No smallness condition
enters the identities in this section.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

structure Relabel where
  F : ℝ → ℝ
  j : ℝ → ℝ
  s : ℝ → ℝ
  s₁ : ℝ → ℝ

structure Drift where
  p : ℝ → ℝ
  p₁ : ℝ → ℝ

def Drift.Regular (p : Drift) := ∀ t ∈ strip, HasDerivAt p.p (p.p₁ t) t

namespace Relabel
variable (r : Relabel)

structure Regular : Prop where
  cont : ContinuousOn r.F heights
  maps : MapsTo r.F heights heights
  open_maps : MapsTo r.F strip strip
  orient : ∀ t ∈ strip, 0 < r.j t
  derivative : ∀ t ∈ strip, HasDerivAt r.F (r.j t) t
  shift : ∀ t ∈ strip, HasDerivAt r.s (r.s₁ t) t

variable (g : Profile) (z : Twist) (p : Drift)

/-- Pullback of E dT² + G da'² with dT = j dt, da' = da+s dt. -/
def sky : Sky where
  E t := (r.j t)^2*(g.metric (r.F t)).E + (r.s t)^2*(g.metric (r.F t)).G
  H t := r.s t * (g.metric (r.F t)).G
  G t := (g.metric (r.F t)).G
  H₁ t := r.s₁ t * (g.metric (r.F t)).G +
    r.s t * ((g.metric (r.F t)).G₁ * r.j t)
  G₁ t := (g.metric (r.F t)).G₁ * r.j t

def field : Axial where
  P := p.p
  b t := z.b (r.F t) - r.s t * p.p t
  P₁ := p.p₁
  b₁ t := z.b₁ (r.F t) * r.j t - (r.s₁ t * p.p t + r.s t * p.p₁ t)

/-- The angular component of the pushforward recovers b. -/
theorem push (t : ℝ) :
    (r.field z p).b t + r.s t * (r.field z p).P t = z.b (r.F t) := by
  simp [field]

theorem dual : (r.sky g).dual (r.field z p) = g.dual z ∘ r.F := by
  funext t
  dsimp [Sky.dual,sky,field,Profile.dual]
  ring

theorem mixed_num (t : ℝ) :
    let q := r.sky g
    let X := r.field z p
    q.G t*q.lieMixed X t - q.H t*q.lieAz X t =
      (g.metric (r.F t)).G^2 * z.b₁ (r.F t) * r.j t := by
  dsimp [sky,field,Sky.lieMixed,Sky.lieAz]
  ring

namespace Regular
variable {r : Relabel} (h : Regular r)
include h

theorem determinant (t) (ht : t ∈ strip) :
    (r.sky g).det t = (r.j t * g.w (r.F t))^2 := by
  have hg := radius_pos (h.open_maps ht)
  dsimp [Sky.det,sky,Profile.metric]
  field_simp
  ring

theorem density (t) (ht : t ∈ strip) :
    (r.sky g).area t = r.j t * g.w (r.F t) := by
  rw [Sky.area,h.determinant g t ht]
  exact Real.sqrt_sq (mul_pos (h.orient t ht) (g.w_pos _)).le

theorem positive (t) (ht : t ∈ strip) :
    0 < (r.sky g).G t ∧ 0 < (r.sky g).det t := by
  refine ⟨(g.positive (h.open_maps ht)).2,?_⟩
  rw [h.determinant g t ht]
  exact pow_pos (mul_pos (h.orient t ht) (g.w_pos _)) _

/-- Meridional drift and angular shift cancel from the whole flux. -/
theorem flux (t) (ht : t ∈ strip) :
    (r.sky g).area t * (r.sky g).mixed (r.field z p) t =
      g.w (r.F t) * (R (r.F t)^2 * z.b₁ (r.F t)) := by
  have hj := h.orient t ht
  have hw := g.w_pos (r.F t)
  rw [Sky.mixed,r.mixed_num,h.determinant g t ht,h.density g t ht]
  change _ * ((g.w (r.F t) * R (r.F t))^2 * _ * _ / _) = _
  field_simp

theorem metric {g : Profile} (hg : g.Regular) (t) (ht : t ∈ strip) :
    HasDerivAt (r.sky g).H ((r.sky g).H₁ t) t ∧
    HasDerivAt (r.sky g).G ((r.sky g).G₁ t) t := by
  have hd := (hg.metric_G (r.F t) (h.open_maps ht)).comp t (h.derivative _ ht)
  exact ⟨(h.shift _ ht).fun_mul hd,hd⟩

theorem vector {z : Twist} {p : Drift} (hz : z.Regular) (hp : p.Regular)
    (t) (ht : t ∈ strip) :
    HasDerivAt (r.field z p).P ((r.field z p).P₁ t) t ∧
    HasDerivAt (r.field z p).b ((r.field z p).b₁ t) t := by
  have hd := (hz.d₀ (r.F t) (h.open_maps ht)).comp t (h.derivative _ ht)
  exact ⟨hp t ht,hd.fun_sub ((h.shift t ht).fun_mul (hp t ht))⟩

end Regular
end Relabel
end Vacuum.Fixed.Zonal
