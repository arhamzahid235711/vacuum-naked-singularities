module

public import Vacuum.Exterior.GluedDecay

/-!
Construction of the stationary inverse across the dividing latitude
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

open Rotation Travel
namespace Atlas

variable {n : ℕ} {κ s β ε z : ℝ} {J : ℝ → Axial.Jet} {A B : Front}

variable (a : Atlas n κ s β ε z J A B) (S : A.Push κ) (T : B.Push κ)
include a

theorem decay_fixed {K : Set Label} (hK : IsCompact K)
    {f g : Two} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (he : pulls f g) :
    ∃ M ≥ (0:ℝ), ∀ t, 0 ≤ t → size n (S.apply f t) K (M * Real.exp (-(ε^2/8)*t)) := by
  obtain ⟨C,hC,h⟩ := a.decay S hK
  obtain ⟨p,hp,hu⟩ := compact_size hf (compact_side a.profile.middle a.first.pole)
  obtain ⟨q,_,hv⟩ := compact_size hg (compact_side a.profile.middle a.second.pole)
  exact ⟨C*max p q,by positivity,h _ _ hf hg he _ (le_max_of_le_left hp)
    (fun i hi x hx => (hu i hi x hx).trans (le_max_left _ _))
    (fun i hi x hx => (hv i hi x hx).trans (le_max_right _ _))⟩

/-- The bound is taken on a full closed neighbourhood in the chart,
even at points of the invariant circle. In particular the derivatives
computed here are ordinary derivatives through order n. -/
theorem inverse_at (x : Label) :
    IntegrableOn (fun t => S.apply A.shearSource t x) (Ioi (0:ℝ)) ∧
      ContDiffAt ℝ n (S.inverse A.shearSource) x := by
  let F := Function.uncurry (S.apply A.shearSource)
  have hr : Resolvent.regular F n := fun _ ht _ =>
    S.smooth_joint a.first.db (A.regular_operator a.first.ds) a.first.source ht
  obtain ⟨M,_,h⟩ := a.decay_fixed S (isCompact_closedBall x 1) a.first.source a.second.source
    (a.agree.source a.first a.second)
  have hd : 0 < ε^2/8 := by have := a.twist; positivity
  let K := Metric.closedBall x 1
  have hb : Resolvent.bounded F n K M (ε^2/8) := fun j hj t ht => h t ht.le j hj
  have hx : x ∈ interior K := mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)
  exact ⟨Resolvent.integrable hd hr hb (interior_subset hx),
    ((Resolvent.smooth hr hb hd).contDiffAt (isOpen_interior.mem_nhds hx)).neg⟩

theorem inverse_smooth : ContDiff ℝ n (S.inverse A.shearSource) :=
  contDiff_iff_contDiffAt.mpr (fun x => (a.inverse_at S x).2)

theorem inverse_pulls : pulls (S.inverse A.shearSource) (T.inverse B.shearSource) := by
  intro x hx
  have hi := (a.flip.inverse_at T (inversion x)).1
  rw [Travel.inverse,Travel.inverse,map_neg,← (matrix x).integral_comp_comm hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact a.agree.evolve a.first a.second a.profile S T
    (a.agree.source a.first a.second) (le_of_lt ht) x hx

theorem stationary_equation :
    let H := S.inverse A.shearSource
    ∀ x, A.transport H κ x = A.shearSource x ∧ (H x).transpose = H x ∧ tr A.g H x = 0 := by
  intro H x
  have ha := A.source_algebra a.first.regular.positive a.first.regular.metric
  have hj := (a.inverse_at S x).1
  have hh := inverse_sym S a.first.regular (fun y => (ha y).1) hj
  refine ⟨?_,hh,inverse_trace S a.first.regular (fun y => (ha y).2) hj⟩
  have hD : DifferentiableAt ℝ H x := (a.inverse_at S x).2.differentiableAt
    (by have := a.nmin; simp only [ne_eq,Nat.cast_eq_zero];omega)
  rw [← A.generator_eq hD hh]
  exact S.inverse_equation (a.first.db.of_le (by simp))
    ((A.regular_operator a.first.ds).of_le (by simp)) a.first.source.continuous
    (K := univ) (fun y _ => (a.inverse_at S y).1)
    (fun _ _ => mapsTo_univ _ _) (mem_univ x) hD

end Atlas
end Change
end Vacuum.Exterior
