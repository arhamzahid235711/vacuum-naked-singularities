module

public import Vacuum.Geometry.CovariantCurvature
public import Vacuum.Geometry.SpinPrincipal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
Application of the real Weyl decomposition to the Riemann tensor and
to each of its covariant derivatives in an actual vacuum chart.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

namespace Lorentz

variable (M : Lorentz) {x : Vec}

theorem nablaR_cyclic (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (a b c d : Vec) :
    M.nablaR x a b c d + M.nablaR x a c d b + M.nablaR x a d b c = 0 := by
  have he : (fun y => M.R y b c d + M.R y c d b + M.R y d b c) =ᶠ[𝓝 x] fun _ => 0 :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => M.first_bianchi hy b c d
  have e := D_congr he a
  have h := M.R_diff hx h₃
  rw [D_add a ((h _ _ _).fun_add (h _ _ _)) (h _ _ _), D_add a (h _ _ _) (h _ _ _),
    D_const] at e
  have hΓ := congrArg (M.Γ x a) (M.first_bianchi hx b c d)
  simp only [map_add, map_zero] at hΓ
  unfold nablaR
  have hb := M.first_bianchi hx (M.Γ x a b) c d
  have hc := M.first_bianchi hx b (M.Γ x a c) d
  have hd := M.first_bianchi hx b c (M.Γ x a d)
  calc
    _ = (D a (fun y => M.R y b c d) x + D a (fun y => M.R y c d b) x +
           D a (fun y => M.R y d b c) x) +
       (M.Γ x a (M.R x b c d) + M.Γ x a (M.R x c d b) + M.Γ x a (M.R x d b c)) -
       (M.R x (M.Γ x a b) c d + M.R x c d (M.Γ x a b) + M.R x d (M.Γ x a b) c) -
       (M.R x b (M.Γ x a c) d + M.R x (M.Γ x a c) d b + M.R x d b (M.Γ x a c)) -
       (M.R x b c (M.Γ x a d) + M.R x c (M.Γ x a d) b + M.R x (M.Γ x a d) b c) := by abel
    _ = 0 := by rw [e,hΓ,hb,hc,hd]; simp

/-- Linear map used to contract the derivative of the curvature. -/
def nablaREnd (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (a c d : Vec) : Vec →ₗ[ℝ] Vec where
  toFun := fun b => M.nablaR x a b c d
  map_add' := by
    intro b v
    unfold nablaR
    simp only [M.R_add_left, map_add]
    rw [D_add a (M.R_diff hx h₃ b c d) (M.R_diff hx h₃ v c d)]
    abel
  map_smul' := by
    intro r b
    unfold nablaR
    simp only [M.R_smul_left,map_smul,RingHom.id_apply,smul_add,smul_sub]
    rw [D_smul a (differentiableAt_const r) (M.R_diff hx h₃ b c d), D_const,
      zero_smul, add_zero]

end Lorentz

namespace Spin

/-- Local real null tetrad ordered N,L,e₁,e₂. -/
abbrev Tetrad := Slot → Vec → Vec

def screenVectors (E : Tetrad) (x : Vec) : Fin 2 → Vec := ![E 2 x,E 3 x]

structure NullAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop where
  screen : M.IsScreen x (E 0 x) (screenVectors E x)
  partner : M.IsPartner x (E 0 x) (E 1 x) (screenVectors E x)
  unit : M.gram x (screenVectors E x) = 1

structure FrameAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop where
  near : ∀ᶠ y in 𝓝 x, NullAt M E y
  diff : ∀ i, DifferentiableAt ℝ (E i) x

def components (M : Lorentz) (E : Tetrad) (x : Vec) : Tensor := fun i j k l =>
  M.rm x (E i x) (E j x) (E k x) (E l x)

def covComponents (M : Lorentz) (E : Tetrad) (x u : Vec) : Tensor := fun i j k l =>
  M.g x (M.nablaR x u (E i x) (E j x) (E l x)) (E k x)

def covSlots (M : Lorentz) (E : Tetrad) (x : Vec) (d : Slot) : Tensor :=
  covComponents M E x (E d x)

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem FrameAt.here (h : FrameAt M E x) : NullAt M E x := h.near.self_of_nhds

theorem NullAt.inside (h : NullAt M E x) : x ∈ M.domain := h.screen.at_point

theorem NullAt.trace_zero (h : NullAt M E x) {F : Vec →ₗ[ℝ] Vec}
    (ht : ∑ i, F (axis i) i = 0) :
    -M.g x (F (E 0 x)) (E 1 x) - M.g x (F (E 1 x)) (E 0 x) +
    2 * M.g x (F (E 2 x)) (E 2 x) + 2 * M.g x (F (E 3 x)) (E 3 x) = 0 := by
  have e := h.screen.trace h.partner F
  rw [ht, Fin.sum_univ_two, M.screenDual_apply, M.screenDual_apply, h.unit] at e
  simp [Fin.sum_univ_two, screenVectors] at e
  rw [M.g_symm h.inside (F _), M.g_symm h.inside (F _), M.g_symm h.inside (F _),
    M.g_symm h.inside (F _)]
  linear_combination -2 * e

theorem NullAt.weyl (h : NullAt M E x) (hv : M.IsVacuum) : Weyl (components M E x) := by
  refine ⟨fun i j k l => M.rm_skew _ _ _ _ _, fun i j k l => M.rm_exchange h.inside _ _ _ _,
    fun i j k l => M.rm_cyclic h.inside _ _ _ _, ?_⟩
  intro i j
  exact h.trace_zero (F := M.REnd x (E i x) (E j x)) (hv x h.inside _ _)

theorem NullAt.cov_weyl (h : NullAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) (u : Vec) : Weyl (covComponents M E x u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k l
    rw [covComponents, covComponents, M.nablaR_skew x u (E i x), map_neg, neg_apply]
  · intro i j k l
    exact M.nablaR_exchange h.inside h₃ _ _ _ _ _
  · intro i j k l
    have e := congrArg (fun v => M.g x v (E l x))
      (M.nablaR_cyclic h.inside h₃ u (E i x) (E j x) (E k x))
    simpa only [covComponents,map_add,add_apply,map_zero,zero_apply] using e
  · intro i j
    apply h.trace_zero (F := M.nablaREnd h.inside h₃ u (E i x) (E j x))
    exact (M.trace_nablaR h.inside h₃ u (E i x) (E j x)).trans (M.nablaRic_zero hv h.inside _ _ _)

theorem NullAt.bianchi (h : NullAt M E x) (h₃ : ContDiffAt ℝ 3 M.g x) :
    Cyclic (covSlots M E x) := by
  intro u i j k l
  have e := congrArg (fun v => M.g x v (E k x))
    (M.second_bianchi h.inside h₃ (E u x) (E i x) (E j x) (E l x))
  simpa only [covSlots,covComponents,map_add,add_apply,map_zero,zero_apply] using e

end Spin
end Vacuum.Geometry
