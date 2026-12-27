module

public import Vacuum.Geometry.CovariantCurvature
import Mathlib.Tactic.Abel

/-!
The actual differential and contracted vacuum Bianchi identities yield
an energy equation for the curvature two-form with any two chosen slot
fields. Its right-hand side involves no derivatives of curvature.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable (M : Lorentz) {x : Vec} {X Y T : Vec → Vec}

def slotDiv (X Y : Vec → Vec) (x v : Vec) : ℝ :=
  ∑ i, M.slotTerm X Y x (axis i) v i

def slotCurl (X Y : Vec → Vec) (x u v w : Vec) : ℝ :=
  M.g x (M.slotTerm X Y x u v) w + M.g x (M.slotTerm X Y x v w) u +
    M.g x (M.slotTerm X Y x w u) v

theorem curvatureField_skew (X Y : Vec → Vec) (hx : x ∈ M.domain) :
    M.Skew x (M.curvatureField X Y x) :=
  M.curvatureEnd_skew hx _ _

theorem curvature_div (hv : M.IsVacuum) (hx : x ∈ M.domain)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (v : Vec) :
    M.formDiv (M.curvatureField X Y) x v = M.slotDiv X Y x v := by
  have h := M.vacuum_divergence hv hx h₃ (X x) (Y x) v
  unfold divR at h
  simp only [formDiv, M.nabla_curvatureField hx h₃ hX hY, Pi.add_apply, Pi.neg_apply,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, h, neg_zero, zero_add, slotDiv]

theorem curvature_pair_deriv (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (u v w : Vec) :
    M.g x (M.nablaOp (M.curvatureField X Y) x u v) w =
      M.g x (M.nablaR x u v w (Y x)) (X x) + M.g x (M.slotTerm X Y x u v) w := by
  rw [M.nabla_curvatureField hx h₃ hX hY, map_add, add_apply, map_neg, neg_apply,
    M.nablaR_exchange hx h₃, M.nablaR_skew x u w v, map_neg, neg_apply, neg_neg]

/-- Alternating Bianchi, including the two varying frame slots. -/
theorem curvature_curl (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (u v w : Vec) :
    M.formCurl (M.curvatureField X Y) x u v w = M.slotCurl X Y x u v w := by
  have h := congrArg (fun z => M.g x z (X x)) (M.second_bianchi hx h₃ u v w (Y x))
  simp only [map_add, add_apply, map_zero, zero_apply] at h
  simp only [formCurl, M.curvature_pair_deriv hx h₃ hX hY, slotCurl]
  rw [← sub_eq_zero]
  convert h using 1
  abel

/-- Quadratic current for the spacetime Riemann tensor and moving frame. -/
def curvatureCurrent (X Y T : Vec → Vec) (x : Vec) : Vec :=
  stressCurrent (M.curvatureField X Y x) (T x)

/-- Geometric lower-order terms in its divergence. -/
def curvatureError (X Y T : Vec → Vec) (x : Vec) : ℝ :=
  let A := M.curvatureField X Y x
  M.slotDiv X Y x (A (T x)) -
    (∑ i, M.slotCurl X Y x (axis i) (T x) (A (M.raised x i))) / 2 +
    M.deformation A T x

theorem curvatureCurrent_diff (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hT : DifferentiableAt ℝ T x) :
    DifferentiableAt ℝ (M.curvatureCurrent X Y T) x :=
  stressCurrent_diff (M.curvatureField_diff hx h₃ hX hY) hT

/-- Divergence of the curvature current in an actual vacuum chart. -/
theorem curvature_energy (hv : M.IsVacuum) (hx : x ∈ M.domain)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hT : DifferentiableAt ℝ T x) :
    M.divergence (M.curvatureCurrent X Y T) x = M.curvatureError X Y T x := by
  have hs : ∀ᶠ y in 𝓝 x, M.Skew y (M.curvatureField X Y y) :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => M.curvatureField_skew X Y hy
  unfold curvatureCurrent
  rw [M.stress_divergence hx (M.curvatureField_diff hx h₃ hX hY) hT hs,
    M.curvature_div hv hx h₃ hX hY]
  simp only [M.curvature_curl hx h₃ hX hY, curvatureError]

theorem curvature_energy_parallel (hv : M.IsVacuum) (hx : x ∈ M.domain)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hT : DifferentiableAt ℝ T x)
    (px : ∀ u, M.cov id u X x = 0) (py : ∀ u, M.cov id u Y x = 0)
    (pt : ∀ u, M.cov id u T x = 0) :
    M.divergence (M.curvatureCurrent X Y T) x = 0 := by
  have hz (u v : Vec) : M.slotTerm X Y x u v = 0 := by
    simp [slotTerm,curvatureEnd_apply,px,py,R,D]
  rw [M.curvature_energy hv hx h₃ hX hY hT]
  simp [curvatureError, slotDiv, slotCurl, hz, deformation, pt, stressCurrent]

end Vacuum.Geometry.Lorentz
