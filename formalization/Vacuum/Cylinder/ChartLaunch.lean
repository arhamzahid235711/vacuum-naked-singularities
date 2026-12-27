module

public import Vacuum.Cylinder.PhysicalBox

/-!
# Uniform small solutions with space-time dependent symmetric coefficients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

namespace System

variable {ι : Type} [Fintype ι] {m : ℕ} {q : Event} {ℓ M T : ℝ}
  {S : System ι} {U : Wave.Field ι} {V : ℝ → Wave.Field ι}

def rescale (q : Event) (ℓ : ℝ) (V : ℝ → Wave.Field ι) (s : ℝ) : Wave.Field ι :=
  fun i y => V (q.1+ℓ*s) i (q.2+ℓ • y)

structure Box (S : System ι) (m : ℕ) (q : Event) (ℓ T M : ℝ)
    (U : Wave.Field ι) (W : ℝ → Wave.Field ι) : Prop where
  init : W q.1 = fun i x => U i (unitSpace q ℓ x)
  smooth : ∀ i (z : Event), |z.1-q.1| < T*ℓ →
    ContDiffAt ℝ ∞ (fun y : Event => W y.1 i y.2) z
  energy : ∀ s, |s| ≤ T → Slice 4 (rescale q ℓ W s) ∧ size m (rescale q ℓ W s) ≤ M
  equation : ∀ t, |t-q.1| < T*ℓ → ∀ i x, ‖x-q.2‖ ≤ 2*ℓ →
    HasDerivAt (fun s => W s i x) (S.rhs (t,x) (W t) i x) t

omit [Fintype ι] in
theorem unscale_read (h : 0 < ℓ) : rescale q ℓ (unscale q ℓ V) = V := by
  funext s i y
  simp [rescale,unscale,unitTime,unitSpace,mul_div_cancel_left₀ _ h.ne',
    inv_smul_smul₀ h.ne']

theorem UnitSolution.box (P : S.UnitSolution m q ℓ T M U V) (h : 0 < ℓ) :
    S.Box m q ℓ T M U (unscale q ℓ V) := by
  refine ⟨unscaled_init P,unscaled_reg P h,?_,fun _ ht i _ hx => unscaled_time P h ht i hx⟩
  rw [unscale_read h]
  exact P.closed

theorem UnitSolution.mono {C : ℝ} (P : S.UnitSolution m q ℓ T M U V) (h : M ≤ C) :
    S.UnitSolution m q ℓ T C U V :=
  ⟨P.init,P.smooth,fun _ ht => ⟨(P.closed _ ht).1,(P.closed _ ht).2.trans h⟩,P.solve⟩

/-- The base points, bounds, scale and initial perturbations are quantified
in that order. T is arbitrary but fixed before choosing the scale. The
same top Sobolev order is available at every subsequent cut. -/
theorem chart_launch (S : System ι) {K : Set Event} (hK : IsCompact K)
    (h : ∀ p ∈ K, S.localAt p) (hm : 7 ≤ m) (hT : 0 < T) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ K, ∀ ℓ, 0 < ℓ → ℓ ≤ b →
    ∀ ε > (0:ℝ), ε ≤ b^2 → ∀ U, Slice 4 U → size m U ≤ ε →
    ∃ W, Box S m q ℓ T (C*ε) U W := by
  classical
  choose! b hb C hc go using fun p (hp : p ∈ K) => S.unit_exists (h p hp) hm hT
  obtain ⟨I,hi,cover⟩ := hK.elim_nhds_subcover (fun p => ball p (b p))
    (fun p hp => ball_mem_nhds _ (hb _ hp))
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p ∈ I, d ≤ b p :=
    (eventually_all_finset I).mpr fun p hp =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hb p (hi p hp)))
  have hD : ∀ᶠ D : ℝ in atTop, ∀ p ∈ I, C p ≤ D :=
    (eventually_all_finset I).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨d,d₀,hb'⟩ := (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and hd |>.exists
  obtain ⟨D,D₀,hc'⟩ := ((eventually_gt_atTop 0).and hD).exists
  refine ⟨d,d₀,D,D₀,fun q hq ℓ hl hl' ε he he' U hu hU => ?_⟩
  obtain ⟨p,hp,hq'⟩ := mem_iUnion₂.mp (cover hq)
  rw [mem_ball,dist_eq_norm] at hq'
  obtain ⟨W,hW⟩ := go p (hi p hp) q hq'.le ℓ
    (by rw [abs_of_pos hl]; exact hl'.trans (hb' p hp)) ε he
    (he'.trans (pow_le_pow_left₀ d₀.le (hb' p hp) 2)) U hu hU
  exact ⟨_,(hW.mono (mul_le_mul_of_nonneg_right (hc' p hp) he.le)).box hl⟩

end System
end Vacuum.Cylinder
