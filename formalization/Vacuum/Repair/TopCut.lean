module

public import Vacuum.Repair.SmoothIterate

/-!
# Fixed smooth cutoffs do not alter the highest derivative feedback
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {d : ℝ} {S : Stage m d} {b C A M : ℝ} {F : Family} {χ : Scalar}

lemma lower_cut (hα : 0 < S.α) (hα' : S.α < 1)
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (hf : Weighted m S.α 0 S.a M χ) :
    Lower m S.α S.a d 0 S.r (fun _ => χ) := by
  refine ⟨fun _ => hs, ⟨M,fun _ => hf⟩,?_⟩
  intro v _ _
  obtain ⟨L,hL⟩ := smooth_jets_weighted S.core hα hα' S.weight hs hc m v
  rw [add_zero]
  exact ⟨L,fun _ => hL⟩

theorem Variation.cut_top (hα : 0 < S.α) (hα' : S.α < 1) (hb : 0 ≤ b)
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (hf : Weighted m S.α 0 S.a M χ)
    (h : Variation S b C A F) (w : Word) (hw : 0 < w.length) (he : w.length = S.r) :
    ∃ B : ℝ, ∀ n z, S.budget n z →
      Weighted m S.α (d+b) S.a (B+productCost m 0*M*A*z) (jet w (χ*F n)) := by
  have hr : 0 < S.r := he ▸ hw
  have hd := S.weight
  obtain ⟨N,hN⟩ := (lower_cut hα hα' hc hs hf).mixed S.core hd le_rfl hb (h.lower hr) w hw he
  rw [zero_add] at hN
  obtain ⟨L,hL⟩ := smooth_jets_weighted S.core hα hα' hd hs hc m w
  obtain ⟨B,hB⟩ := h.top w hw he
  refine ⟨N + (productCost m d * L * C + productCost m 0 * M * B), fun n z hz => ?_⟩
  have HH := hL.mul S.core hd (h.base n)
  have JJ := hf.mul S.core le_rfl (hB n z hz)
  rw [zero_add, mul_comm χ] at JJ
  have hh := (hN n).add (HH.add JJ)
  simp only [prolong, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, sub_add_cancel] at hh
  exact hh.mono S.core (le_of_eq (by ring))

theorem Variation.affine_top (hα : 0 < S.α) (hα' : S.α < 1) (hb : 0 ≤ b)
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (hf : Weighted m S.α 0 S.a M χ)
    (h : Variation S b C A F) (w : Word) (hw : 0 < w.length) (he : w.length = S.r)
    {f : Scalar} (h₀ : ContDiff ℝ ∞ f) :
    ∃ B : ℝ, ∀ n z, S.budget n z →
      Weighted m S.α (d+b) S.a (B+productCost m 0*M*A*z) (jet w (-(χ*(f+F n)))) := by
  obtain ⟨L,hL⟩ := smooth_jets_weighted S.core hα hα' (add_nonneg S.weight hb)
    (hs.mul h₀) (hc.mul_right (f' := f)) m w
  obtain ⟨B,hB⟩ := h.cut_top hα hα' hb hc hs hf w hw he
  have hr : 0 < S.r := he ▸ hw
  refine ⟨L + B, fun n z hz => ?_⟩
  rw [mul_add, jet_neg, jet_add_smooth (f := χ*f) (g := χ*F n)
    (hs.mul h₀) (hs.mul ((h.lower hr).smooth n)), add_assoc]
  exact (hL.add (hB n z hz)).neg

namespace Packet

theorem affine_top {U : ℕ → Potential} (hα : 0 < S.α) (hα' : S.α < 1) (hb : 0 ≤ b)
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (hf : Weighted m S.α 0 S.a M χ)
    (h : Packet S b C A U) (w : Word) (hw : 0 < w.length) (he : w.length = S.r)
    {V : Potential} (h₀ : Potential.Smooth V) :
    ∃ B ≥ (1:ℝ), ∀ n z, S.budget n z →
      Potential.Bound m S.α (d+b) S.a (B+productCost m 0*M*A*z)
        (Potential.prolong w (-Potential.product χ (V+U n))) := by
  obtain ⟨B,hB,hF,hG⟩ := common_bound (h.scalar.affine_top hα hα' hb hc hs hf w hw he h₀.1)
    (fun i => (h.vector i).affine_top hα hα' hb hc hs hf w hw he (h₀.2 i))
    (fun _ _ hle h' n z hz => (h' n z hz).mono S.core (add_le_add_left hle _))
    (fun _ _ _ hle h' n z hz => (h' n z hz).mono S.core (add_le_add_left hle _))
  exact ⟨B,hB,fun n z hz => ⟨hF n z hz,fun i => hG i n z hz⟩⟩

end Packet
end Vacuum.Repair
