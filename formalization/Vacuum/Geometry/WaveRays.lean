module

public import Vacuum.Geometry.FlatCone
public import Vacuum.Geometry.PlaneWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
An actual cone of null geodesics in the plane wave. Both transverse
directions vary, with hyperbolic and circular Jacobi factors.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.PlaneWave

open Wave FlatCone Real Set

/-- From u=t+z, v=t−z, x, y to coordinate vectors. -/
def embed (u v a b : ℝ) : Vec := ![(u+v)/2,a,b,(u-v)/2]

@[simp] theorem ell_embed (u v a b : ℝ) : ℓ (embed u v a b) = u := by
  simp [ell,embed]
  ring

theorem embed_deriv {u v a b : ℝ → ℝ} {u' v' a' b' s : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun t => embed (u t) (v t) (a t) (b t)) (embed u' v' a' b') s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (hu.fun_add hv).div_const 2
  · exact ha
  · exact hb
  · exact (hu.fun_sub hv).div_const 2

def speed (y : Label) : ℝ := 8 / den y

theorem speed_pos (y : Label) : 0 < speed y := div_pos (by norm_num) (den_pos y)

def position (κ : ℝ) (p : Pars) : Vec :=
  let y := p.2
  let u := speed y * p.1
  let w := κ*u
  embed u ((y 0 ^ 2 * sinh (2*w) + y 1 ^ 2 * sin (2*w)) / (8*κ))
    (y 0 * sinh w / (2*κ)) (y 1 * sin w / (2*κ))

def velocity (κ : ℝ) (p : Pars) : Vec :=
  let y := p.2
  let r := speed y
  let w := κ * (r * p.1)
  embed r (r/4 * (y 0 ^ 2 * cosh (2*w) + y 1 ^ 2 * cos (2*w)))
    (r*y 0/2 * cosh w) (r*y 1/2 * cos w)

def acceleration (κ : ℝ) (p : Pars) : Vec :=
  let y := p.2
  let r := speed y
  let w := κ * (r * p.1)
  embed 0 (κ*r^2/2 * (y 0 ^ 2 * sinh (2*w) - y 1 ^ 2 * sin (2*w)))
    (κ*r^2*y 0/2 * sinh w) (-κ*r^2*y 1/2 * sin w)

theorem position_regular (κ : ℝ) (p : Pars) : ContDiffAt ℝ 3 (position κ) p := by
  have h : ContDiffAt ℝ 3 (fun q : Pars => speed q.2) p := by
    have hd : ContDiffAt ℝ 3 (fun q : Pars => den q.2) p := by unfold den; fun_prop
    exact contDiffAt_const.div hd (den_pos _).ne'
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [position,embed,div_eq_mul_inv] <;> fun_prop

variable {κ : ℝ}

theorem velocity_at_vertex (κ : ℝ) (y : Label) : velocity κ (0,y) = sky y := by
  have h := (den_pos y).ne'
  ext i
  fin_cases i <;> simp [velocity,embed,sky,speed] <;> field_simp <;> try unfold den
  all_goals ring

theorem position_deriv (hk : κ ≠ 0) (y : Label) (s : ℝ) :
    HasDerivAt (position κ ∘ ray y) (velocity κ (s,y)) s := by
  have hu := (hasDerivAt_id' s).const_mul (speed y)
  have hw := hu.const_mul κ
  have h₂ := hw.const_mul 2
  have hv := (((h₂.sinh.const_mul (y 0 ^ 2)).fun_add
    (h₂.sin.const_mul (y 1 ^ 2))).div_const (8*κ))
  have ha := (hw.sinh.const_mul (y 0)).div_const (2*κ)
  have hb := (hw.sin.const_mul (y 1)).div_const (2*κ)
  convert embed_deriv hu hv ha hb using 1
  · rfl
  unfold velocity
  dsimp only
  congr 1 <;> field_simp
  ring

theorem velocity_deriv (κ : ℝ) (y : Label) (s : ℝ) :
    HasDerivAt (velocity κ ∘ ray y) (acceleration κ (s,y)) s := by
  have hu := (hasDerivAt_id' s).const_mul (speed y)
  have hw := hu.const_mul κ
  have h₂ := hw.const_mul 2
  have hv := ((h₂.cosh.const_mul (y 0 ^ 2)).fun_add
    (h₂.cos.const_mul (y 1 ^ 2))).const_mul (speed y / 4)
  have ha := hw.cosh.const_mul (speed y * y 0 / 2)
  have hb := hw.cos.const_mul (speed y * y 1 / 2)
  convert embed_deriv (hasDerivAt_const s (speed y)) hv ha hb using 1
  · rfl
  unfold acceleration
  dsimp only
  congr 1 <;> ring

theorem equation (κ : ℝ) (p : Pars) :
    acceleration κ p + (space κ).Γ (position κ p) (velocity κ p) (velocity κ p) = 0 := by
  ext i
  rw [Pi.add_apply,gamma]
  simp only [velocity,ell_embed,position,acceleration,sinh_two_mul,sin_two_mul]
  fin_cases i <;> simp [embed,beam] <;> field_simp <;> ring

theorem D_position (hk : κ ≠ 0) : D radial (position κ) = velocity κ := by
  funext p
  have h := ((position_regular κ p).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := ray p.2) p.1 (ray_deriv p.2 p.1)
  exact h.unique (position_deriv hk p.2 p.1)

theorem D_velocity (hk : κ ≠ 0) : D radial (velocity κ) = acceleration κ := by
  funext p
  have hd : DifferentiableAt ℝ (velocity κ) p := by
    rw [← D_position hk]
    exact D_diff radial ((position_regular κ p).of_le (by norm_num))
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := ray p.2) p.1 (ray_deriv p.2 p.1)
  exact h.unique (velocity_deriv κ p.2 p.1)

/-- A launch in an everywhere nonflat vacuum solution. There is no
rank condition imposed at positive radii in the definition of launch. -/
def launch (hk : κ ≠ 0) (T : ℝ) (hT : 0 < T) : Launch (space κ) where
  T := T
  duration := hT
  U := univ
  open_labels := isOpen_univ
  o := 0
  E := ContinuousLinearEquiv.refl ℝ Vec
  ortho := at_origin κ
  sky := sky
  time := fun _ _ => rfl
  light := fun y _ => light y
  σ := position κ
  point y _ := by ext i; fin_cases i <;> simp [position,embed]
  velocity y _ := by rw [D_position hk]; exact velocity_at_vertex κ y
  inside := fun _ _ _ _ => mem_univ _
  regular := fun _ _ _ _ => position_regular κ _
  affine t _ y _ := by rw [Lorentz.cov,D_position hk,D_velocity hk]; exact equation κ _

end Vacuum.Geometry.PlaneWave
