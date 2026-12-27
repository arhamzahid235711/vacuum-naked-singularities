module

public import Vacuum.Global.ReducedClock

/-!
# A past disk with a strict speed margin

A strict one-sided differential inequality on a compact set of
normalized velocities gives a single open enlargement whose small
backward disks lie on the required side. This is a pointwise result
and the time of validity need not be uniform in the top point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real Metric
namespace Vacuum.Global.Cylinder

theorem wider_disk {D : Set R4} {w : R4 → ℝ} {L : R4 →L[ℝ] ℝ} {P : R4 → Prop}
    (hc : IsCompact D) (hd : HasFDerivAt w L 0) (hn : ∀ v ∈ D, L v < 0)
    (hp : ∀ᶠ x in 𝓝 (0 : R4), w 0 < w x → P x) :
    ∃ O : Set R4, IsOpen O ∧ D ⊆ O ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ v ∈ O, P ((-h) • v) := by
  obtain ⟨b,hb,hB⟩ := hc.exists_forall_le' L.continuous.neg.continuousOn
    (a := 0) (fun v hv => neg_pos.mpr (hn v hv))
  obtain ⟨R,hR⟩ := hc.bddAbove_image continuous_norm.continuousOn
  let M := max 1 (R+1)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let O := {v : R4 | ‖v‖ < M} ∩ {v : R4 | b/2 < -L v}
  refine ⟨O,(isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const L.continuous.neg),?_,?_⟩
  · intro v hv
    have hr : ‖v‖ ≤ R := hR (mem_image_of_mem _ hv)
    exact ⟨lt_of_lt_of_le (show ‖v‖ < R+1 by linarith only [hr]) (le_max_right _ _),
      (half_lt_self hb).trans_le (hB _ hv)⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp
    (hp.and (hd.isLittleO.def (show 0 < (b/2)/M by positivity)))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ/M by positivity)] with h hh
  intro v hv
  have hnorm : ‖(-h) • v‖ = h * ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hh.1]
  have hsmall : dist ((-h) • v) 0 < δ := by
    rw [dist_zero_right,hnorm]
    exact (mul_lt_mul_of_pos_left hv.1 hh.1).trans ((lt_div_iff₀ hm).mp hh.2)
  obtain ⟨himp,herr⟩ := hs hsmall
  apply himp
  simp only [sub_zero,hnorm,map_smul,smul_eq_mul,Real.norm_eq_abs] at herr
  have hbound : b/2/M * (h*‖v‖) ≤ h*(b/2) := by
    calc
      _ ≤ b/2/M * (h*M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (show ‖v‖ ≤ M from hv.1.le) hh.1.le) (by positivity)
      _ = _ := by field_simp
  linarith only [(abs_le.mp herr).1,hbound,mul_lt_mul_of_pos_left
    (show b/2 < -L v from hv.2) hh.1]

/-- The graph chart at its centre. Its first coordinate is τ. The
points of the normalized velocity disk include all causal directions,
with both radial and angular motion. -/
def speedDisk (g : Bilinear4) : Set R4 := {v | v 0 = 1 ∧ g v v ≤ 0}

def timeProjection : R4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

theorem weight_derivative {W : Type*} {Θ : ℝ × W → ℝ}
    {C : ℝ} {Φ : R4 → ℝ × W} {L : R4 →L[ℝ] ℝ}
    (ht : HasFDerivAt (Prod.fst ∘ Φ) timeProjection 0)
    (hd : HasFDerivAt (Θ ∘ Φ) L 0) :
    HasFDerivAt (weight C Θ ∘ Φ)
      (exp (-C*(Φ 0).1) • L +
        Θ (Φ 0) • exp (-C*(Φ 0).1) • (-C) • timeProjection) 0 :=
  (ht.const_mul (-C)).exp.mul hd

end Vacuum.Global.Cylinder
