module

public import Vacuum.Exterior.ChangeJets
public import Vacuum.Exterior.PullSource

/-!
Transport in the two physically marked sky charts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Change
open Vacuum.Exterior.Angular Front Forward

open Rotation
open scoped Matrix

/-- A tensor relation on the whole overlap, independent of any choice
of dividing circle. -/
def pulls (f g : Two) := ∀ x, x ≠ 0 → f x = matrix x (g (inversion x))

/-- The three lower-order fields needed from the incoming constraints.
The drift has its own explicit formula in terms of the physical latitude.
There is no matching condition on the unknown stationary shear. -/
structure Glue (A B : Front) : Prop where
  g : pulls A.g B.g
  η : ∀ x, x ≠ 0 → A.η x = jac inversion x *ᵥ B.η (inversion x)
  C : ∀ x, x ≠ 0 → A.C x = B.C (inversion x)

theorem reverse_jac {x : Label} (hx : x ≠ 0) :
    jac inversion x * jac inversion (inversion x) = 1 := by
  have hd := (inversion_smooth hx 1).differentiableAt one_ne_zero
  have hd' := (inversion_smooth (inversion_ne hx) 1).differentiableAt one_ne_zero
  have he : inversion ∘ inversion =ᶠ[𝓝 x] id :=
    (eventually_ne_nhds hx).mono fun _ h => twice h
  rw [jac_eq hd,jac_eq hd',← mat_comp,← fderiv_comp x hd' hd,
    he.fderiv_eq,fderiv_id]
  ext i j
  simp [mat_apply,e,FlatCone.basis,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem pulls.flip {f g : Two} (h : pulls f g) : pulls g f := by
  intro x hx
  rw [h _ (inversion_ne hx),twice hx,matrix,matrix,congruence_apply,congruence_apply,
    ← mul_assoc,← mul_assoc,reverse_jac hx,one_mul,mul_assoc,← Matrix.transpose_mul,
    reverse_jac hx,Matrix.transpose_one,mul_one]

theorem Glue.flip {A B : Front} (h : Glue A B) : Glue B A := by
  refine ⟨h.g.flip,fun x hx => ?_,fun x hx => ?_⟩
  · rw [h.η _ (inversion_ne hx),twice hx,Matrix.mulVec_mulVec,reverse_jac hx,Matrix.one_mulVec]
  rw [h.C _ (inversion_ne hx),twice hx]

/-- Finite regularity at a pole is part of the input. One extra angular
derivative of the drift and generator is used by flow dependence. -/
structure Chart (n : ℕ) (κ s : ℝ) (J : ℝ → Axial.Jet) (A : Front) : Prop where
  pole : s^2 = 1
  velocity : A.b = drift s J
  regular : A.Regular κ
  db : ContDiff ℝ (n+1:ℕ) A.b
  ds : ContDiff ℝ (n+1:ℕ) (A.spin κ)
  dη : Differentiable ℝ A.η
  source : ContDiff ℝ n A.shearSource

variable {n : ℕ} {κ s : ℝ} {J : ℝ → Axial.Jet} {A B : Front}

theorem Glue.patch (h : Glue A B) (a : Chart n κ s J A) (b : Chart n κ (-s) J B)
    {x : Label} (hx : x ≠ 0) : Patch inversion A B x := by
  refine ⟨inversion_smooth hx _, (eventually_ne_nhds hx).mono h.g, ?_,
    a.regular.metric _, b.regular.metric _,a.db.differentiable (by simp) _,
    b.db.differentiable (by simp) _⟩
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [a.velocity,b.velocity,inverted_drift a.pole J hy]

theorem Glue.source (h : Glue A B) (a : Chart n κ s J A) (b : Chart n κ (-s) J B) :
    pulls A.shearSource B.shearSource := by
  intro x hx
  have hu := eventually_ne_nhds hx
  exact source_eq a.regular.positive b.regular.positive
    (hu.mono fun _ hy => h.patch a b hy) (hu.mono h.η) (a.dη _) (b.dη _) (h.C _ hx)

theorem Glue.evolve (h : Glue A B) (a : Chart n κ s J A) (b : Chart n κ (-s) J B)
    {δ z : ℝ} (hp : Profile J δ z) (S : A.Push κ) (T : B.Push κ)
    {f g : Two} (hf : pulls f g) {t : ℝ} (ht : 0 ≤ t) :
    pulls (S.apply f t) (T.apply g t) := by
  intro x hx
  have hh (r) (hr : 0 ≤ r) := avoid_pole S a.pole hp a.velocity hx hr
  exact apply_eq S T a.regular.positive b.regular.positive (b.db.of_le (by simp))
    (B.regular_operator b.ds).continuous (fun r hr => h.patch a b (hh r hr))
    (fun r hr => hf _ (hh r hr)) ht

end Change
end Vacuum.Exterior
