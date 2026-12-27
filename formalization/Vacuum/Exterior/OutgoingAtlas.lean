module

public import Vacuum.Exterior.AffinePullback

/-!
Selecting and matching both outgoing affine data sets with a single sheet length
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

open Sheet Rotation

/-- The equations below precede the stationary shear. In particular no
condition is imposed on the field A.h to be replaced by the inverse. -/
def Lower (A : Front) (κ : ℝ) :=
  ∀ x, A.scalar κ x ∧
    ((2 - A.δ x) • A.η x - lieOne A.b A.η x =
       (1/2 : ℝ) • (divergence A.g A.S x - (fun i => d i A.δ x))) ∧
    (2*(gauss A.g x - tr A.g (cov A.g A.η) x -
      Vacuum.Exterior.Angular.inner A.g A.η A.η x) =
      (1 - A.δ x + 2*κ)*A.C x - act A.b A.C x)

structure Bounds (A : Front) (P F : ℝ) : Prop where
  source : ∀ z, ‖(A.g z)⁻¹ * A.shearSource z‖ ≤ F
  cut : ∀ x, A.C x ∈ Icc (1:ℝ) 3 ∧ distortion (A.g x) ≤ P ∧ price (A.g x) ≤ P

namespace Atlas

variable {n : ℕ} {κ s β ε z : ℝ} {J : ℝ → Axial.Jet} {A B : Front}

theorem compatible (a : Atlas n κ s β ε z J A B) (S : A.Push κ)
    (h : Lower A κ) : (selected S).compatible κ :=
  fun x => ⟨(h x).1,(h x).2.1,(h x).2.2,a.stationary_equation S x⟩

variable {c : Clock} {P F : ℝ}

theorem solve (a : Atlas n c.κ s β ε z J A B) (S : A.Push c.κ)
    (hw : c.a ≤ 1 ∧ allowance P F c.a ≤ 1/8)
    (h : Lower A c.κ) (hb : Bounds A P F) :
    Solved c (selected S) n P F (terminal (A := selected S) S c.a) := by
  have hK := a.fixed_cost S (fun y => (hb.cut y).2.2) hb.source
  have hd : 0 < ε^2/5 := by have := a.twist; positivity
  have hR : (selected S).Regular c.κ := ⟨a.first.regular.positive, a.first.regular.metric,
    a.first.regular.rate,a.first.regular.slot⟩
  exact outgoing_along (A := selected S) S hw (le_trans (by decide : 1 ≤ 2) a.nmin)
    (a.compatible S h) hR (a.inverse_smooth S) a.first.db a.first.ds
    hd a.damping hK hb.source hb.cut


/-- The overlap law includes the metric and expansion at both endpoints.
All angular derivatives here concern the terminal tensor. Angular
regularity of the affine ODE solution is a separate parameter problem. -/
theorem outgoing_pair (P F : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ c : Clock, c.a ≤ a₀ →
      ∀ {n : ℕ} {s β ε z : ℝ} {J : ℝ → Axial.Jet} {A B : Front},
      Atlas n c.κ s β ε z J A B →
      Lower A c.κ → Lower B c.κ → Bounds A P F → Bounds B P F →
      ∃ (S : A.Push c.κ) (T : B.Push c.κ),
        let U := selected S
        let V := selected T
        let H := terminal (A := U) S c.a
        let L := terminal (A := V) T c.a
        Solved c U n P F H ∧ Solved c V n P F L ∧
        pulls U.h V.h ∧ (∀ v ∈ Ioc 0 c.a, pulls (H v) (L v)) ∧
        ∀ (hf : U.frozen c.a c.κ H) (hf' : V.frozen c.a c.κ L) (v : ℝ), v ∈ Icc 0 c.a →
          pulls (c.metric hf v) (c.metric hf' v) ∧
          ∀ x, x ≠ 0 → c.theta hf v x = c.theta hf' v (inversion x) := by
  obtain ⟨a₀,h₀,hw⟩ := small_interval P F
  refine ⟨a₀,h₀,?_⟩
  intro c ha n s β ε z J A B a h h' hb hb'
  obtain ⟨S⟩ := a.exists_flow
  obtain ⟨T⟩ := a.flip.exists_flow
  have hu := a.solve S (hw c.a ⟨c.positive,ha⟩) h hb
  have hv := a.flip.solve T (hw c.a ⟨c.positive,ha⟩) h' hb'
  have hh := a.inverse_pulls S T
  refine ⟨S,T,hu,hv,hh,fun _ ht => a.terminal_match S T ht,?_⟩
  intro hf hf' v hV
  obtain ⟨_,hu'⟩ := hu.2.2
  obtain ⟨_,hv'⟩ := hv.2.2
  have hm (x : Label) (hx : x ≠ 0) :=
    cut_match (hu' x).1 (hv' (inversion x)).1 (a.agree.g _ hx) (hh _ hx)
      (a.agree.C _ hx) (fun _ ht => a.terminal_match S T ht _ hx) hV
  exact ⟨fun x hx => (hm x hx).1,fun x hx => (hm x hx).2⟩

end Atlas
end Change
end Vacuum.Exterior
