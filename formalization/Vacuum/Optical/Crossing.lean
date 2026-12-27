module

public import Vacuum.Analysis.Junction
public import Vacuum.Optical.Convergence

/-!
# A classical derivative off one cut

An integrable, almost everywhere derivative by itself does not give a
primitive. We use classical differentiability on the two open pieces,
continuity at the joining parameter, and absolute integrability.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Interval
namespace Vacuum.Optical

variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem fundamental_across (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (g x) x)
    (hi : IntegrableOn g (Icc a b)) :
    (∫ s in a..b, g s) = f b - f a := by
  have step {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) (hc : c ∉ Ioo u v) :
      (∫ s in u..v, g s) = f v - f u := by
    have sub := Icc_subset_Icc hu hv
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hf.mono sub)
      (fun t ht => h t (Ioo_subset_Ioo hu hv ht) (fun e => hc (e ▸ ht)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (hi.mono_set sub))
  by_cases hc : c ∈ Ioo a b
  · have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1.le).mpr
      (hi.mono_set (Icc_subset_Icc_right hc.2.le))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2.le).mpr
      (hi.mono_set (Icc_subset_Icc_left hc.1.le))
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
      step le_rfl hc.2.le hc.1.le (by simp),
      step hc.1.le le_rfl hc.2.le (by simp)]
    ring
  exact step le_rfl le_rfl hab hc

theorem primitive_across (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (g x) x)
    (hi : IntegrableOn g (Icc a b)) :
    EqOn (Junction.primitive a (f a) g) f (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro x hx
  have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  rw [Junction.primitive, fundamental_across (c := c) hx.1 (hf.mono sub)
    (fun t ht => h t (Ioo_subset_Ioo le_rfl hx.2 ht)) (hi.mono_set sub)]
  ring

theorem no_impulse {d : ℝ} (hc : c ∈ Ioo a b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, x ≠ d → HasDerivAt f (g x) x)
    (hi : IntegrableOn g (Icc a b)) : Junction.NoImpulse a b c f g := by
  have hab := (lt_trans hc.1 hc.2).le
  have he := primitive_across hab hf h hi
  have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi
  have eq (ψ : ℝ → ℝ) :
      (∫ x in a..b, Junction.primitive a (f a) g x * deriv ψ x) =
        ∫ x in a..b, f x * deriv ψ x :=
    intervalIntegral.integral_congr fun _ hx => congrArg (· * _) (he hx)
  refine ⟨hg,(Junction.ac (f a) hg).congr he,?_,?_⟩
  · intro ψ hψ
    rw [← eq ψ,Junction.weak (f a) hg hψ,he left_mem_uIcc,he right_mem_uIcc]
  · intro w hw
    apply Junction.no_atom (f a) hg hc
    intro ψ hψ ha hb
    rw [eq ψ]
    exact hw ψ hψ ha hb

end Vacuum.Optical
