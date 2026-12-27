module

public import Vacuum.Repair.SectionEstimate

/-!
# Local stability at arbitrary spatial orders with no differentiated symbol loss
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r c T R b τ : ℝ}

theorem local_energy_stability (L : Law ι r) (m : ℕ)
    (hc : 0 ≤ c) (hs : L.transmission c) (hb : 0 ≤ b) (hR : b+c*τ < R) (hT : τ < T) :
    ∃ C ≥ (0:ℝ), ∀ p U V, Solves L T p R U → Solves L T p R V →
      (∀ z ∈ cyl T p R, Level (m+1) r U z) →
      (∀ z ∈ cyl T p R, Level (m+1) r V z) →
      ∀ e : ℝ, (∀ y, ‖y-p‖ < R → Gap m e U V (0,y)) →
      ∀ t, |t| ≤ τ → ∀ i (w : Word), w.length ≤ m →
        sectionSquare p b (atTime (piece w (U i) - piece w (V i)) t) ≤ C*e^2 := by
  induction m generalizing ι with
  | zero =>
    obtain ⟨K,hK⟩ := L.rates
    obtain ⟨a,ha,hA⟩ := exists_between hR
    refine ⟨_,sectionCost_nonneg ι a b c τ (lowerCost ι r K),
      fun p U V u v hu hv e he t ht i w hw => ?_⟩
    have hw' : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact (hK.linear hc hs u v hu hv).both_bound hb ha hA ht hT
      (fun x hx j => he x hx j [] le_rfl) i
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := ih L.tangent (L.tangent_signal hs)
    refine ⟨C,hC,fun p U V u v hu hv e he t ht i w hw => ?_⟩
    have hh := h p (enrich U) (enrich V) (u.step hu) (v.step hv)
      (fun z hz => (hu z hz).step) (fun z hz => (hv z hz).step)
      e (fun y hy => (he y hy).step) t ht
    cases w using List.reverseRecOn with
    | nil => exact hh (none,i) [] (Nat.zero_le _)
    | append_singleton w k =>
      rw [piece_append,piece_append]
      exact hh (some k,i) w (by simpa using hw)


end Wave
end Vacuum.Repair
