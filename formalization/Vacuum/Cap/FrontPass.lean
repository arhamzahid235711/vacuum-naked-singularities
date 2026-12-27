module

public import Vacuum.Cap.WeightedFlux

/-!
Removal of the movable positive cut. The admissible trace is the
continuous extension of the U1 differences at zero. Neither a
trace of the singular extreme nor its pointwise convergence at
the front is used.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory
open scoped Topology

variable {P Q : Face} {n : ℕ} {a v σ ε K : ℝ}

theorem time_power (P Q : Face) (C : Cutoff) (hs : σ ∈ Ioc 0 1) (a v : ℝ) :
    timeFlux P Q C (scaled hs) a v = v ^ σ * timeFlux P Q C divider a v := by
  rw [timeFlux,timeFlux,← integral_const_mul]
  congr 1
  ext y
  simp only [timeFlow,Face.tilt,Face.scaleFlux,Face.measured,scaled,Pi.smul_apply,
    smul_eq_mul,power,(read_clock v y).1]
  ring

namespace Slab

def bulk (P Q : Face) (hs : σ ∈ Ioc 0 1) (a : ℝ) :=
  pairIntegral a (1/5) (P.weightedMass (scaled hs)) (Q.weightedMass (scaled hs))

def bill (P Q : Face) (C : Cutoff) (K ε σ : ℝ) :=
  512*coefficient * (K * ε^2 * pairIntegral 0 (1/5) P.curvature Q.curvature) +
    P.seam C σ + Q.seam C σ

def change (P Q : Face) (C : Cutoff) (hs : σ ∈ Ioc 0 1) (a : ℝ) :=
  timeFlux P Q C (scaled hs) a 2 - timeFlux P Q C (scaled hs) a 1 +
    (constant C - 1024*σ) * bulk P Q hs a

theorem with_cut (h : Slab P Q n ε) (hr : Recovered P Q ε K) (C : Cutoff)
    (hs : σ ∈ Ioc 0 1) (ha : a ∈ positive) (ht : a ≤ 31/169) :
    change P Q C hs a ≤ bill P Q C K ε σ +
      (P.lower C (scaled hs) a + Q.lower C (scaled hs) a) := by
  have hp := h.north.toPositive.control ha.1 (le_refl (1/5))
  have hq := h.south.toPositive.control ha.1 (le_refl (1/5))
  have hw := h.windows ha
  have he := signed_window hr hw le_rfl hp hq C (scaled hs)
  rw [hw.time_split C (scaled hs) (fun _ _ hx => scaled_zero hs hx)] at he
  unfold change bill bulk
  unfold pairIntegral at he ⊢
  linarith only [he,hp.weighted C hs ht,hq.weighted C hs ht]

theorem change_limit (h : Slab P Q n ε) (C : Cutoff) (hs : σ ∈ Ioc 0 1) :
    Tendsto (change P Q C hs) (𝓝[>] (0:ℝ)) (𝓝 (change P Q C hs 0)) := by
  have h₁ := h.time_limit (show (1:ℝ) ∈ rangeV by constructor <;> norm_num) C (scaled hs)
  have h₂ := h.time_limit (show (2:ℝ) ∈ rangeV by constructor <;> norm_num) C (scaled hs)
  have hc := pair_limit (h.north.toPositive.mass_finite (scaled hs))
    (h.south.toPositive.mass_finite (scaled hs))
  exact (h₂.sub h₁).add (hc.const_mul (constant C - 1024*σ))

theorem no_cut (h : Slab P Q n ε) (hr : Recovered P Q ε K) (C : Cutoff)
    (hs : σ ∈ Ioc 0 1) : change P Q C hs 0 ≤ bill P Q C K ε σ := by
  apply le_of_forall_pos_le_add
  intro r hr'
  apply le_of_tendsto (h.change_limit C hs)
  filter_upwards [approaching, Ioc_mem_nhdsGT (show (0:ℝ) < 31/169 by norm_num),
    lower_small h.north.toPositive h.south.toPositive hr'] with s ha ht he
  exact (h.with_cut hr C hs ha ht.2).trans
    (add_le_add_right (he (h.windows ha) C (scaled hs)) _)

theorem bulk_nonneg (h : Slab P Q n ε) (hs : σ ∈ Ioc 0 1) :
    0 ≤ bulk P Q hs 0 := by
  have hp (F : Face) (hf : F.Pair n ε) :
      0 ≤ boxIntegral 0 (1/5) (F.weightedMass (scaled hs)) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem working_measurable,
      ae_restrict_of_ae (Wedge.away 0 0)] with x hx hu
    exact mul_nonneg ((scaled hs).range x (hf.sample x hx hu).region).1
      (F.curvature_nonneg x)
  exact add_nonneg (hp P h.north) (hp Q h.south)

theorem signed (h : Slab P Q n ε) (hr : Recovered P Q ε K) (C : Cutoff)
    (hs : σ ∈ Ioc 0 1) (hσ : σ ≤ constant C / 2048) :
    (2:ℝ) ^ σ * timeFlux P Q C divider 0 2 - timeFlux P Q C divider 0 1 +
      constant C / 2 * bulk P Q hs 0 ≤ bill P Q C K ε σ := by
  apply le_trans _ (h.no_cut hr C hs)
  rw [change,time_power,time_power,Real.one_rpow,one_mul]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (by linarith only [hσ]) (h.bulk_nonneg hs)

end Slab
/-- The positive annular inequality on the entire dyadic slab,
with the transport, corrected Weyl and Codazzi costs recovered.
No trace of W₀, W₁ or auxiliary current at u=0 is postulated. -/
theorem annular_slab :
    ∃ K : ℝ, 0 < K ∧ ∀ P Q n ε, Slab P Q n ε → K*ε^2 ≤ 1 →
      Recovered P Q ε K ∧
      ∀ C : Cutoff, ∀ σ : ℝ, ∀ hs : σ ∈ Ioc 0 1, σ ≤ constant C / 2048 →
      (2:ℝ) ^ σ * timeFlux P Q C divider 0 2 - timeFlux P Q C divider 0 1 +
        constant C / 2 * Slab.bulk P Q hs 0 ≤ Slab.bill P Q C K ε σ := by
  obtain ⟨K,hK,h⟩ := physical_recovery
  exact ⟨K,hK,fun P Q n ε hq hg => by
    have hr := h P Q n ε hq.physical hg
    exact ⟨hr,fun C _ hs hσ => hq.signed hr C hs hσ⟩⟩

end Vacuum.Cap.Comparison
