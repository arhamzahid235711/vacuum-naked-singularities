module

public import Vacuum.Geometry.Curvature
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A transition of coordinate spacetimes, given by the equality of the
actual metric components after pullback. Derive invertibility of its
differential and the connection transformation from Koszul and the
symmetry of the second derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

structure IsometryAt (M N : Lorentz) (Φ : Vec → Vec) (x : Vec) : Prop where
  domain : x ∈ M.domain
  target : Φ x ∈ N.domain
  smooth : ContDiffAt ℝ 2 Φ x
  metric : ∀ᶠ y in 𝓝 x, ∀ a b, N.g (Φ y) (D a Φ y) (D b Φ y) = M.g y a b

def push (Φ X : Vec → Vec) (x : Vec) := D (X x) Φ x

namespace IsometryAt

variable {M N : Lorentz} {Φ X : Vec → Vec} {x : Vec} (h : IsometryAt M N Φ x)
include h

theorem germ : ∀ᶠ y in 𝓝 x, IsometryAt M N Φ y := by
  filter_upwards [M.isOpen.eventually_mem h.domain,
    h.smooth.continuousAt.eventually (N.isOpen.eventually_mem h.target),
    h.smooth.eventually (by simp),eventually_eventually_nhds.mpr h.metric] with y hy hv hh he
  exact ⟨hy,hv,hh,he⟩

theorem diff : DifferentiableAt ℝ Φ x := h.smooth.differentiableAt (by simp)

theorem pairing (a b : Vec) : N.g (Φ x) (D a Φ x) (D b Φ x) = M.g x a b :=
  h.metric.self_of_nhds a b

theorem injective : Function.Injective (fderiv ℝ Φ x) := by
  intro a b he
  apply M.g_ext h.domain
  intro c
  rw [← h.pairing,← h.pairing b c]
  exact congrArg (fun v => N.g (Φ x) v (D c Φ x)) he

theorem surjective : Function.Surjective (fderiv ℝ Φ x) :=
  (LinearMap.injective_iff_surjective (f:=(fderiv ℝ Φ x).toLinearMap)).mp h.injective

theorem D_metric (a b c : Vec) :
    D a M.g x b c =
      N.g (Φ x) (N.cov Φ a (D b Φ) x) (D c Φ x) +
      N.g (Φ x) (N.cov Φ a (D c Φ) x) (D b Φ x) := by
  have he : N.pair Φ (D b Φ) (D c Φ) =ᶠ[𝓝 x] fun y => M.g y b c :=
    h.metric.mono fun _ hy => hy b c
  have hd := N.D_pair h.target h.diff (D_diff b h.smooth) (D_diff c h.smooth) a
  rw [D_congr he,D_apply₂_const _ (M.g_diff h.domain)] at hd
  unfold pair at hd
  rwa [N.g_symm h.target (D b Φ x)] at hd

theorem connection (a b : Vec) :
    N.cov Φ a (D b Φ) x = D (M.Γ x a b) Φ x := by
  apply N.g_ext h.target
  intro v
  obtain ⟨c,rfl⟩ := h.surjective v
  change _ = N.g (Φ x) (D (M.Γ x a b) Φ x) (D c Φ x)
  rw [h.pairing,M.koszul h.domain,h.D_metric,h.D_metric,h.D_metric,
    N.cov_torsion h.target h.smooth b a,N.cov_torsion h.target h.smooth c a,
    N.cov_torsion h.target h.smooth c b]
  change N.g (Φ x) _ (D c Φ x) = _
  ring

theorem covariant (a : Vec) (hX : DifferentiableAt ℝ X x) :
    N.cov Φ a (push Φ X) x = D (M.cov id a X x) Φ x := by
  have hd := (h.smooth.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have he : D a (push Φ X) x = D a (D (X x) Φ) x + D (D a X x) Φ x := by
    rw [show D a (D (X x) Φ) x = D a (fderiv ℝ Φ) x (X x) from D_apply_const _ hd _]
    exact D_apply a hd hX
  have hh := h.connection a (X x)
  unfold cov at hh ⊢
  rw [he,D_id,id_eq]
  change D a (D (X x) Φ) x + D (D a X x) Φ x + N.Γ (Φ x) (D a Φ x) (D (X x) Φ x) = _
  rw [add_right_comm,hh]
  unfold D
  rw [map_add,add_comm]

end IsometryAt
end Vacuum.Geometry.Lorentz
