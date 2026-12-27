module

public import Vacuum.Geometry.RoundPhase
public import Vacuum.Geometry.SphericalSpan
public import Vacuum.Geometry.NormalAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Transition of the infinitesimal curvature lift. It is essential here
to differentiate the rotating frame multiplier. Its derivative exactly
accounts for the difference of the two diagonal infinitesimal actions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Filter Complex
open scoped Topology ComplexConjugate

variable {x : Vec} {Y V : Vec → Pack} {p : ℂ}

theorem counterpart_term (m : Mode) (h : angles x ∈ punctured)
    (he : ∀ i, V (changeChart x) i = p * dyadPhase (changePhase x) i * Y x i)
    (i : Fin 5) :
    Lie.action ((counterpart m).generator.A (changeChart x)) (V (changeChart x)) i +
      p * D (m.vector x) (fun y => dyadPhase (changePhase y) i) x * Y x i =
      p * dyadPhase (changePhase x) i * Lie.action (m.generator.A x) (Y x) i := by
  have hn := rotate_next (changePhase_norm h) he i
  have hp := rotate_prev (changePhase_norm h) he i
  have hh (a : Mode) (y : Vec) : Lie.project (a.generator.A y) = a.spin y := rfl
  simp only [Lie.action,hh,term,counterpart_B m h,counterpart_C m h,he,
    dyad_derivative m h]
  linear_combination
    (4-i.val) * (m.spin x).B * hn + i.val * (m.spin x).C * hp

theorem counterpart_lift (m : Mode) (h : angles x ∈ punctured)
    (hy : DifferentiableAt ℝ Y x) (hv : DifferentiableAt ℝ V (changeChart x))
    (he : ∀ᶠ y in 𝓝 x, ∀ i, V (changeChart y) i =
      p * dyadPhase (changePhase y) i * Y y i)
    (i : Fin 5) :
    (counterpart m).generator.lift V (changeChart x) i =
      p * dyadPhase (changePhase x) i * m.generator.lift Y x i := by
  have hf : ((fun y => V y i) ∘ changeChart) =ᶠ[𝓝 x]
      fun y => p * dyadPhase (changePhase y) i * Y y i :=
    he.mono fun _ hh => hh i
  have hd := D_congr hf (m.vector x)
  have hd' := dyad_diff h i
  rw [D_comp _ (differentiableAt_pi.mp hv _) ((chart_smooth h 1).differentiableAt one_ne_zero),
    counterpart_vector m h,D_product ((differentiableAt_const p).fun_mul hd')
      (differentiableAt_pi.mp hy _),D_product (differentiableAt_const p) hd',D_const] at hd
  have ht := counterpart_term m h he.self_of_nhds i
  simp only [Lie.Generator.lift,Pi.add_apply,Lie.D_pi _ hy,Lie.D_pi _ hv]
  change D ((counterpart m).vector (changeChart x)) (fun y => V y i) (changeChart x) +
    Lie.action _ _ _ = _ * (D (m.vector x) (fun y => Y y i) x + Lie.action _ _ _)
  linear_combination hd + ht

theorem counterpart_travel {f g : Vec → ℂ} (m : Mode) (h : angles x ∈ punctured)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (changeChart x))
    (he : ∀ᶠ y in 𝓝 x, g (changeChart y) = p * f y) :
    Calc.travel (counterpart m) g (changeChart x) = p * Calc.travel m f x := by
  have he' : g ∘ changeChart =ᶠ[𝓝 x] fun y => p * f y := he
  have hd := D_congr he' (m.vector x)
  rw [D_comp _ hg ((chart_smooth h 1).differentiableAt one_ne_zero),counterpart_vector m h,
    D_product (differentiableAt_const p) hf,D_const,zero_mul,zero_add] at hd
  exact hd

end Vacuum.Geometry.Spin.Spherical.Round
