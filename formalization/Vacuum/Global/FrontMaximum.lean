module

public import Vacuum.Global.FrontSignal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The squared shear at a maximum of its homogeneous profile

Let R be the positive scale, with either orientation of the
generator parameter. At a maximum of the normalized shear square
R² S, its first derivative vanishes. A scalar nonresonance condition
then bounds the actual tangent curvature on the approximating fronts.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry Geometry.Spin

/-- One marked point of a classical null front. -/
structure SmoothFront where
  metric : Lorentz
  frame : Tetrad
  point : Vec
  adapted : FrontAt metric frame point

namespace SmoothFront

def S (f : SmoothFront) := shearSquare f.metric f.frame f.point

def dS (f : SmoothFront) :=
  D (f.frame 1 f.point) (shearSquare f.metric f.frame) f.point

def drift (f : SmoothFront) :=
  kappa f.metric f.frame f.point - trL f.metric f.frame f.point

def tidal (f : SmoothFront) := tidalSquare f.metric f.frame f.point

theorem bound (f : SmoothFront) :
    (f.dS - 2 * f.drift * f.S)^2 ≤ 2 * f.S * f.tidal := tidal_square_bound f.adapted

end SmoothFront

/-- The three limiting first-order optical measurements. The derivative
is along L at the front. The normalized profile belongs to a compact
angular cut, while only one generator germ is needed at this point. -/
structure FrontLimit {ι W : Type*} (l : Filter ι) (F : ι → SmoothFront)
    (K : Set W) (q : W → ℝ) (ω : W) where
  scale : ℝ → ℝ
  shear : ℝ → ℝ
  angular : ℝ → W
  speed : ℝ
  slope : ℝ
  coeff : ℝ
  pos : 0 < scale 0
  dr : HasDerivAt scale speed 0
  ds : HasDerivAt shear slope 0
  start : angular 0 = ω
  profile : ∀ᶠ t in 𝓝 (0 : ℝ), angular t ∈ K ∧ scale t ^ 2 * shear t = q (angular t)
  values : Tendsto (fun i => (F i).S) l (𝓝 (shear 0))
  derivatives : Tendsto (fun i => (F i).dS) l (𝓝 slope)
  coefficients : Tendsto (fun i => (F i).drift) l (𝓝 coeff)

namespace FrontLimit
variable {ι W : Type*} {l : Filter ι} {F : ι → SmoothFront} {K : Set W}
  {q : W → ℝ} {ω : W} (H : FrontLimit l F K q ω)

/-- At unit scale in the reversed chart this factor is
1 + κ_front − tr l. -/
def gap := H.speed + H.scale 0 * H.coeff

theorem base : H.scale 0 ^ 2 * H.shear 0 = q ω :=
  H.profile.self_of_nhds.2.trans (congrArg q H.start)

theorem positive (hq : 0 < q ω) : 0 < H.shear 0 :=
  pos_of_mul_pos_right (H.base.trans_gt hq) (sq_nonneg _)

theorem derivative (hm : IsMaxOn q K ω) : 2 * H.speed * H.shear 0 + H.scale 0 * H.slope = 0 := by
  have hmax : IsLocalMax (fun t => H.scale t ^ 2 * H.shear t) 0 := by
    filter_upwards [H.profile] with t ht
    rw [H.base,ht.2]
    exact hm ht.1
  simp only [pow_two] at hmax
  have hd := hmax.hasDerivAt_eq_zero ((H.dr.fun_mul H.dr).fun_mul H.ds)
  apply mul_left_cancel₀ H.pos.ne'
  linarith only [hd]

theorem scalar_gap {a : ℝ} (hm : IsMaxOn q K ω) (hq : 0 < q ω)
    (ha : H.scale 0 ^ 4 * a < 2 * H.gap ^ 2 * q ω) :
    2 * H.shear 0 * a < (H.slope - 2 * H.coeff * H.shear 0)^2 := by
  have hs := H.positive hq
  have he : H.scale 0 * (H.slope - 2 * H.coeff * H.shear 0) =
      -2 * H.gap * H.shear 0 := by
    unfold gap
    linarith only [H.derivative hm]
  rw [← H.base] at ha
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (H.scale 0))
  rw [← mul_pow,he]
  have hh : H.scale 0 ^ 2 * a < 2 * H.gap ^ 2 * H.shear 0 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (H.scale 0))
    linarith only [ha]
  linarith only [mul_lt_mul_of_pos_right hh hs]

theorem lower {a : ℝ} (hm : IsMaxOn q K ω) (hq : 0 < q ω)
    (ha : H.scale 0 ^ 4 * a < 2 * H.gap ^ 2 * q ω) :
    ∀ᶠ i in l, a < (F i).tidal := by
  have hleft := (H.values.const_mul 2).mul_const a
  have hright := (H.derivatives.sub ((H.coefficients.const_mul 2).mul H.values)).pow 2
  filter_upwards [hleft.eventually_lt hright (H.scalar_gap hm hq ha),
    H.values.eventually (eventually_gt_nhds (H.positive hq))] with i hi hs
  exact lt_of_mul_lt_mul_left (hi.trans_le (F i).bound)
    (mul_nonneg (by norm_num) hs.le)

theorem lower_positive (hm : IsMaxOn q K ω) (hq : 0 < q ω) (hg : H.gap ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, a < (F i).tidal := by
  have hp := H.pos
  have hs := sq_pos_of_ne_zero hg
  obtain ⟨a,ha,ha'⟩ := exists_between
    (show 0 < 2 * H.gap ^ 2 * q ω / H.scale 0 ^ 4 by positivity)
  exact ⟨a,ha,H.lower hm hq (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp ha')⟩

end FrontLimit
end Vacuum.Global
