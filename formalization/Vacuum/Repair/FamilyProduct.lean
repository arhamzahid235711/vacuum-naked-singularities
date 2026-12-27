module

public import Vacuum.Repair.FamiliesPDE

/-!
# A Cartesian Leibniz estimate retaining an exact leading term
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {Ω : Type*} {F G : Fields Ω} {e : Ω → ℝ}

theorem estimate_product {P : Fields Ω → Prop}
    (add : ∀ {A B}, P A → P B → P (A+B)) (hf : Nice F) (hg : Nice G) (w : Word)
    (h : ∀ u v : Word, u.length+v.length = w.length → P (partJet u F * partJet v G)) :
    P (partJet w (F*G)) := by
  induction w using List.reverseRecOn generalizing F G with
  | nil => exact h [] [] rfl
  | append_singleton w i ih =>
    rw [partJet_mul hf hg]
    apply add
    · apply ih ((hf.jet [i])) hg
      intro u v he
      rw [← partJet_append]
      exact h _ _ (by simp; omega)
    apply ih hf (hg.jet [i])
    intro u v he
    rw [← partJet_append]
    exact h _ _ (by simp; omega)

theorem Controlled.jet_product (hf : Nice F) (hg : Nice G) (w : Word)
    (h : ∀ u v : Word, u.length+v.length = w.length →
      Controlled e (partJet u F * partJet v G)) :
    Controlled e (partJet w (F*G)) :=
  estimate_product Controlled.add hf hg w h

theorem SupBound.jet_product (hf : Nice F) (hg : Nice G) (w : Word)
    (h : ∀ u v : Word, u.length+v.length = w.length →
      SupBound (partJet u F * partJet v G)) :
    SupBound (partJet w (F*G)) :=
  estimate_product SupBound.add hf hg w h

theorem Controlled.jet_commutator (hf : Nice F) (hg : Nice G) (w : Word)
    (h : ∀ u v : Word, u.length+v.length = w.length → 0 < u.length →
      Controlled e (partJet u F * partJet v G)) :
    Controlled e (partJet w (F*G) - F * partJet w G) := by
  induction w using List.reverseRecOn generalizing G with
  | nil =>
    change Controlled e (F*G-F*G)
    rw [sub_self]
    exact Controlled.zero e
  | append_singleton w i ih =>
    rw [partJet_mul hf hg, partJet_append,add_sub_assoc]
    apply Controlled.add
    · apply Controlled.jet_product (hf.jet [i]) hg
      intro u v he
      rw [← partJet_append]
      exact h _ _ (by simp; omega) (by simp)
    apply ih (hg.jet [i])
    intro u v he hu
    rw [← partJet_append]
    exact h _ _ (by simp; omega) hu

lemma Controlled.jet_sum {ι : Type*} (s : Finset ι) (f : ι → Fields Ω)
    (hf : ∀ i ∈ s, Nice (f i)) (w : Word)
    (h : ∀ i ∈ s, Controlled e (partJet w (f i))) :
    Controlled e (partJet w (fun q x => ∑ i ∈ s, f i q x)) := by
  rw [partJet_sum s f hf]
  exact Controlled.sum _ (fun i => partJet w (f i)) h

lemma SupBound.jet_sum {ι : Type*} (s : Finset ι) (f : ι → Fields Ω)
    (hf : ∀ i ∈ s, Nice (f i)) (w : Word)
    (h : ∀ i ∈ s, SupBound (partJet w (f i))) :
    SupBound (partJet w (fun q x => ∑ i ∈ s, f i q x)) := by
  rw [partJet_sum s f hf]
  exact SupBound.sum _ (fun i => partJet w (f i)) h

end Wave
end Vacuum.Repair
