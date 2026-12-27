module

public import Vacuum.Exterior.SkyCharts

/-!
Uniform angular decay on arbitrary compact subsets of a pole chart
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

/-- One physical angular datum in the two charts. The diameter of the
invariant domains, the damping margin and the number of derivatives are
fixed before taking the infinite-time integral. -/
structure Atlas (n : ℕ) (κ s β ε z : ℝ) (J : ℝ → Axial.Jet) (A B : Front) : Prop where
  nmin : 2 ≤ n
  twist : 0 < ε
  growth : 0 ≤ β
  loss : n * β < 1/100
  profile : Profile J (β*ε^2/4) z
  first : Chart n κ s J A
  second : Chart n κ (-s) J B
  agree : Glue A B
  damping : ∀ y, A.σ κ y ≤ -(ε^2/5)
  damping' : ∀ y, B.σ κ y ≤ -(ε^2/5)

variable {n : ℕ} {κ s β ε z : ℝ} {J : ℝ → Axial.Jet} {A B : Front}

namespace Atlas

variable (a : Atlas n κ s β ε z J A B)
include a

theorem flip : Atlas n κ (-s) β ε z J B A :=
  ⟨a.nmin,a.twist,a.growth,a.loss,a.profile,a.second,by rw [neg_neg]; exact a.first,
    a.agree.flip,a.damping',a.damping⟩

theorem exists_flow : Nonempty (A.Push κ) := by
  obtain ⟨K,hK⟩ := drift_lipschitz a.first.pole a.profile
  exact Travel.nonempty (b := A.b) (K := K) (by rwa [a.first.velocity])
    (A.regular_operator a.first.ds).continuous

variable (S : A.Push κ) (T : B.Push κ)

theorem disk_estimate :
    ∃ C ≥ (0:ℝ), ∀ f : Two, ContDiff ℝ n f → ∀ m, 0 ≤ m → size n f (side z s) m →
      ∀ t, 0 ≤ t → size n (S.apply f t) (side z s) (C*m * Real.exp (-(ε^2/8)*t)) := by
  obtain ⟨C,hC,h⟩ := side_decay S a.first.regular a.nmin a.first.db a.first.ds a.twist
    a.growth a.loss a.profile a.first.pole a.first.velocity a.damping
  exact ⟨C,hC,fun f hf m hm h' t ht i hi => h f hf m hm h' i hi t ht⟩

/-- The constant is chosen before the tensor and its size. The old-field
norm on the far disk enters directly, without an extension estimate. -/
theorem decay {K : Set Label} (hK : IsCompact K) :
    ∃ M ≥ (0:ℝ), ∀ f g : Two, ContDiff ℝ n f → ContDiff ℝ n g → pulls f g →
      ∀ m, 0 ≤ m → size n f (side z s) m → size n g (side z (-s)) m →
      ∀ t, 0 ≤ t → size n (S.apply f t) K (M*m * Real.exp (-(ε^2/8)*t)) := by
  obtain ⟨C,hC,h⟩ := a.disk_estimate S
  obtain ⟨T⟩ := a.flip.exists_flow
  obtain ⟨D,hD,h'⟩ := a.flip.disk_estimate T
  have hz := a.profile.middle
  have hs := a.first.pole
  have hi : MapsTo inversion (K ∩ other z s) (side z (-s)) :=
    fun _ hy => to_side hz hs hy.2
  obtain ⟨L,hL,hl⟩ := transfer n (hK.inter_right (other_closed z s))
    (fun _ hy => other_ne hz hs hy.2) hi
  refine ⟨max C (L*D), le_max_of_le_left hC,?_⟩
  intro f g hf hg he m hm hf' hg' t ht j hj x hx
  rcases le_total 0 (s*(lat s x-z)) with h₁|h₁
  · exact (h f hf m hm hf' t ht j hj x h₁).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) (by positivity))
  have hu := hl _ _ (T.smooth a.second.db (B.regular_operator a.second.ds) hg ht)
    (a.agree.evolve a.first a.second a.profile S T he ht) _ (by positivity : 0 ≤ D*m *
      Real.exp (-(ε^2/8)*t)) (h' _ hg _ hm hg' _ ht)
  refine (hu j hj x ⟨hx,h₁⟩).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hm) (by positivity)

end Atlas
end Change
end Vacuum.Exterior
