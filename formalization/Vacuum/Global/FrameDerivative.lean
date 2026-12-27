module

public import Vacuum.Global.OuterFrame

/-!
# Direct control of the metric derivative from the compactified tetrad

Differentiate the constant Gram matrix on a physical chart germ. At the
base point only the frame, its inverse and its first derivatives are
bounded. In particular this calculation requires neither a bound for a
second fundamental form of the compactified edge nor a limiting value of
any Christoffel symbol there.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem component_bound (a : R4) (i : Fin 4) : |a i| ≤ ‖a‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i

theorem NullScreen.Inward.gram_bound {g : Bilinear4} {T N : R4} {s : NullScreen g T}
    (h : s.Inward N) (a b : R4) : |g (s.synth N a) (s.synth N b)| ≤ 6 * ‖a‖ * ‖b‖ := by
  have hh (i j : Fin 4) : |a i * b j| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul]
    exact mul_le_mul (component_bound a i) (component_bound b j) (abs_nonneg _) (norm_nonneg _)
  rw [h.gram,abs_le]
  constructor <;> linarith only [abs_le.mp (hh 0 1),abs_le.mp (hh 1 0),
    abs_le.mp (hh 2 2),abs_le.mp (hh 3 3)]

namespace OuterFrame
variable {D : CoordinateData} {x : R4} (F : OuterFrame D x)

/-- A local frame field near one point. Its arguments are coordinate
positions and fixed vectors of frame coefficients. -/
structure Germ (C : ℝ) where
  positive : 0 ≤ C
  field : R4 → R4 → R4
  value : ∀ a, field x a = F.s.synth F.N a
  gram : ∀ᶠ y in 𝓝 x, ∀ a b, D.g y (field y a) (field y b) = D.g x (field x a) (field x b)
  regular : ∀ a, DifferentiableAt ℝ (fun y => field y a) x
  upper : ∀ a, ‖F.s.synth F.N a‖ ≤ C * ‖a‖
  lower : ∀ a, ‖a‖ ≤ C * ‖F.s.synth F.N a‖
  derivative : ∀ a z, ‖fderiv ℝ (fun y => field y a) x z‖ ≤ C * ‖a‖ * ‖z‖

namespace Germ
variable {F} {C : ℝ} (G : F.Germ C)

def d (a z : R4) := fderiv ℝ (fun y => G.field y a) x z

theorem identity (h : D.LeviAt x) (z a b : R4) :
    D.g x (F.s.synth F.N a) (G.d b z) +
      (D.g x (G.d a z) (F.s.synth F.N b) +
        fderiv ℝ D.g x z (F.s.synth F.N a) (F.s.synth F.N b)) = 0 := by
  have hd := (h.deriv.hasFDerivAt.clm_apply (G.regular a).hasFDerivAt).clm_apply
    (G.regular b).hasFDerivAt
  have he := hd.unique ((hasFDerivAt_const (D.g x (G.field x a) (G.field x b)) x).congr_of_eventuallyEq
    (G.gram.mono fun _ hy => hy a b))
  simpa [G.value,d] using congrArg (fun f : R4 →L[ℝ] ℝ => f z) he

theorem paired (w a b : R4) :
    |D.g x (G.d a (F.s.synth F.N w)) (F.s.synth F.N b)| ≤
      6 * C ^ 3 * ‖w‖ * ‖a‖ * ‖b‖ := by
  obtain ⟨v,hv⟩ := F.inward.onto (G.d a (F.s.synth F.N w))
  have hp := G.positive
  have h₁ := G.lower v
  rw [hv] at h₁
  have h₂ : ‖v‖ ≤ C * (C * ‖a‖ * (C * ‖w‖)) :=
    h₁.trans (mul_le_mul_of_nonneg_left ((G.derivative a _).trans
      (mul_le_mul_of_nonneg_left (G.upper w) (by positivity))) hp)
  rw [← hv]
  refine (F.inward.gram_bound v b).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg b)]

include G

theorem metric_derivative (h : D.LeviAt x) (w a b : R4) :
    |fderiv ℝ D.g x (F.s.synth F.N w) (F.s.synth F.N a) (F.s.synth F.N b)| ≤
      12 * C ^ 3 * ‖w‖ * ‖a‖ * ‖b‖ := by
  have h₀ := G.identity h (F.s.synth F.N w) a b
  rw [F.s.signature.symm (F.s.synth F.N a)] at h₀
  rw [abs_le]
  constructor <;> linarith only [h₀,abs_le.mp (G.paired w a b),abs_le.mp (G.paired w b a)]

end Germ
end OuterFrame
end Vacuum.Global
