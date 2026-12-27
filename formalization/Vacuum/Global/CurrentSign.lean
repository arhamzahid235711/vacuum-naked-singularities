module

public import Vacuum.Global.CurrentOrder

/-!
# Coercive crossing of the energy current

Only the central adapted frame is used. The spatial flux paired with
the supporting differential is little-o of the total energy.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p U : Vec} {F : Vec → Matrix4} {a : ι → Vec → ℝ} {Q : κ → Field}
  {L : Vec → ℝ}

structure Estimate (L E : Vec → ℝ) (P : Vec → Vec) (p : Vec) : Prop where
  level : ContDiffAt ℝ 1 L p
  regular : ContDiffAt ℝ 1 P p
  nonneg : ∀ x, 0 ≤ E x
  bounded : P =O[𝓝 p] E
  div : divergence P =O[𝓝 p] E
  crossing : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 p, D (P x) L x ≤ -c * E x

theorem spatial_pair (a : ι → Vec → ℝ) (Q : κ → Field)
    (hf : ContDiffAt ℝ 1 F p) (hl : ContDiffAt ℝ 1 L p)
    (hz : ∀ i : Fin 4, i ≠ 0 → D (column F i p) L p = 0) :
    (fun x => ∑ k, ∑ i : Fin 3, flux (Q k) i x * D (column F i.succ x) L x)
      =o[𝓝 p] energy a Q := by
  have hc (i : Fin 3) := D_cont (X := id) hl continuousAt_id (column_c1 hf i.succ).continuousAt
  have hi (k) (i : Fin 3) := coeffo (hc i) (hz i.succ i.succ_ne_zero) (fluxO a Q p k i)
  apply (sumo fun k => sumo (hi k)).congr_left
  intro x
  simp only [id_eq,mul_comm]

theorem crossing (a : ι → Vec → ℝ) (Q : κ → Field)
    (hf : ContDiffAt ℝ 1 F p) (hl : ContDiffAt ℝ 1 L p)
    (hu : D U L p < 0) (he : D (column F 0 p) L p < 0)
    (hz : ∀ i : Fin 4, i ≠ 0 → D (column F i p) L p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 p, D (current U F a Q x) L x ≤ -c * energy a Q x := by
  let m := max (D U L p) (D (column F 0 p) L p)
  have hm : m < 0 := max_lt hu he
  let c := -m / 4
  have hc : 0 < c := by unfold c; linarith
  have h₁ : D U L p < -(2*c) := by unfold c; linarith [show D U L p ≤ m from le_max_left _ _]
  have h₂ : D (column F 0 p) L p < -(2*c) := by
    unfold c
    linarith [show D (column F 0 p) L p ≤ m from le_max_right _ _]
  have hu' : ContinuousAt (D U L) p := D_cont (X := id) hl continuousAt_id continuousAt_const
  have he' : ContinuousAt (fun x => D (column F 0 x) L x) p :=
    D_cont (X := id) hl continuousAt_id (column_c1 hf 0).continuousAt
  refine ⟨c,hc,?_⟩
  filter_upwards [hu'.eventually (eventually_lt_nhds h₁),
    he'.eventually (eventually_lt_nhds h₂),
    (spatial_pair a Q hf hl hz).def hc] with x h₃ h₄ h₅
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _ _)] at h₅
  have h₆ := (le_abs_self _).trans h₅
  have ht := mul_le_mul_of_nonneg_left h₃.le (transportEnergy_nonneg a x)
  have hw := mul_le_mul_of_nonneg_left h₄.le (waveEnergy_nonneg Q x)
  rw [current_pair]
  unfold energy at *
  linarith only [ht,hw,h₆]

theorem Dynamics.estimate (h : Dynamics U p F a Q)
    (hl : ContDiffAt ℝ 1 L p) (hu : D U L p < 0) (he : D (column F 0 p) L p < 0)
    (hz : ∀ i : Fin 4, i ≠ 0 → D (column F i p) L p = 0) :
    Estimate L (energy a Q) (current U F a Q) p :=
  ⟨hl,current_c1 U h.reg h.areg h.qreg,energy_nonneg a Q,currentO U a Q h.reg,
    h.divergenceO,crossing a Q h.reg hl hu he hz⟩

end Vacuum.Global.Restart
