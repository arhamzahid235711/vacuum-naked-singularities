module

public import Vacuum.Global.PastLevels

/-!
# First variation along a family of affinely parametrized geodesics

The derivative of the geodesic energy along the family equals twice
the time derivative of the mixed pairing. This calculation uses only
torsion freedom, metric compatibility and the geodesic equation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Variation
open Geometry

abbrev Param := ℝ × Vec

def time : Param := (1,0)
def spatial (w : Vec) : Param := (0,w)
def atTime (t : ℝ) (x : Vec) := (t,x)
def atPoint (x : Vec) (t : ℝ) := (t,x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Lorentz} {σ K : Param → Vec} {t : ℝ} {x : Vec}

theorem time_derivative {f : Param → E} (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (f ∘ atPoint x) (D time f (t,x)) t :=
  h.hasFDerivAt.comp_hasDerivAt (f := atPoint x) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem spatial_derivative {f : Param → E} (h : DifferentiableAt ℝ f (t,x)) (w : Vec) :
    D w (f ∘ atTime t) x = D (spatial w) f (t,x) := by
  have hd : HasFDerivAt (atTime t) ((0 : Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec)) x :=
    (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  rw [D_comp (f := atTime t) w h hd.differentiableAt]
  unfold D
  rw [hd.fderiv]
  rfl

structure At (M : Lorentz) (σ K : Param → Vec) (p : Param) : Prop where
  inside : σ p ∈ M.domain
  smooth : ContDiffAt ℝ 2 σ p
  vel : DifferentiableAt ℝ K p
  deriv : D time σ =ᶠ[𝓝 p] K
  parallel : M.cov σ time K p = 0

def speed (M : Lorentz) (σ K : Param → Vec) := M.pair σ K K
def mixed (M : Lorentz) (σ K : Param → Vec) (w : Vec) := M.pair σ K (D (spatial w) σ)

namespace At
variable {p : Param} (h : At M σ K p)
include h

theorem diff : DifferentiableAt ℝ σ p := h.smooth.differentiableAt (by norm_num)

theorem speed_diff : DifferentiableAt ℝ (speed M σ K) p :=
  M.pair_diff h.inside h.diff h.vel h.vel

theorem mixed_diff (w : Vec) : DifferentiableAt ℝ (mixed M σ K w) p :=
  M.pair_diff h.inside h.diff h.vel (D_diff _ h.smooth)

theorem speed_constant : D time (speed M σ K) p = 0 := by
  unfold speed
  rw [M.D_pair h.inside h.diff h.vel h.vel]
  simp [Lorentz.pair,h.parallel]

theorem mixed_time (w : Vec) :
    D time (mixed M σ K w) p = D (spatial w) (speed M σ K) p / 2 := by
  unfold mixed speed
  rw [M.D_pair h.inside h.diff h.vel (D_diff _ h.smooth),
    M.D_pair h.inside h.diff h.vel h.vel]
  unfold Lorentz.pair
  rw [h.parallel,M.cov_torsion h.inside h.smooth,M.cov_congr _ h.deriv,
    M.g_symm h.inside (M.cov _ _ _ _),map_zero,zero_apply]
  ring

end At
end Vacuum.Global.Variation
