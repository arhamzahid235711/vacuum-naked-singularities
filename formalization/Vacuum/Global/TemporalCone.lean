module

public import Vacuum.Global.CentreSpeed
public import Vacuum.Global.CausalLink

/-!
# A fixed linear time coordinate in a C¹ Lorentzian extension

A single covector controls every past timelike speed near the putative
endpoint. Comparing the two tilted source directions controls all
derivatives of the embedding by the temporal speed along one ray.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem Lorentzian.causal_pair_ne {g : Bilinear4} {T v : R4} (h : Lorentzian g)
    (hT : g T T < 0) (hv : g v v ≤ 0) (hn : v ≠ 0) : g T v ≠ 0 := by
  obtain ⟨A,k,hk,ht,hA⟩ := h.adapt hT
  obtain ⟨x,rfl⟩ := A.surjective v
  intro he
  rw [← ht,hA,mink_time_left] at he
  have hx : x 0 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  rw [hA] at hv
  have hm := nonpos_of_mul_nonpos_right hv hk
  unfold mink at hm
  rw [hx] at hm
  have hxx : x = 0 := by
    ext i
    fin_cases i
    · exact hx
    all_goals
      change x _ = 0
      apply sq_eq_zero_iff.mp
      norm_num
      nlinarith only [hm,sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  exact hn (by rw [hxx,map_zero])

/-- Positive time increases towards the past of the physical metric,
consistently with the positive scale t on the centre. -/
def TemporalCone (D : CoordinateData) (ℓ : R4 →L[ℝ] ℝ) (L : ℝ) (q : R4) : Prop :=
  ∀ v, D.timelike q (-v) → 0 < ℓ v ∧ ‖v‖ ≤ L * ℓ v

namespace CoordinateData.RegularAt
variable {D : CoordinateData} {q : R4} (h : D.RegularAt q)
include h

theorem time_shell :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 q, ∀ v ∈ sphere (0 : R4) 1,
      D.timelike y v → c < -D.g q (D.T q) v := by
  let P (p : ℝ × R4) (v : R4) := D.timelike p.2 v → p.1 < -D.g q (D.T q) v
  have hp : ∀ᶠ p in 𝓝 ((0 : ℝ),q), ∀ v ∈ sphere (0 : R4) 1, P p v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hy : ContinuousAt (fun z : (ℝ × R4) × R4 => z.1.2) ((0,q),v) :=
      continuousAt_fst.snd
    have hs : ContinuousAt (fun z : (ℝ × R4) × R4 => z.2) ((0,q),v) := continuousAt_snd
    have hg := (h.metric.comp hy).clm_apply hs
    by_cases h₁ : 0 < D.g q v v
    · filter_upwards [continuousAt_const.eventually_lt (hg.clm_apply hs) h₁] with z hz
      exact fun ht => (ht.1.not_ge hz.le).elim
    by_cases h₂ : 0 < D.g q (D.T q) v
    · have ht := ((h.metric.comp hy).clm_apply (h.time.comp hy)).clm_apply hs
      filter_upwards [continuousAt_const.eventually_lt ht h₂] with z hz
      exact fun hu => (hu.2.not_ge hz.le).elim
    have hn : v ≠ 0 := fun he => by simp [he] at hv
    have hneg := (not_lt.mp h₂).lt_of_ne
      (h.signature.causal_pair_ne h.orient (not_lt.mp h₁) hn)
    have hc : ContinuousAt (fun z : (ℝ × R4) × R4 => z.1.1) ((0,q),v) :=
      continuousAt_fst.fst
    have he := ((D.g q (D.T q)).continuous.continuousAt.comp hs).neg
    filter_upwards [hc.eventually_lt he (neg_pos.mpr hneg)] with z hz
    exact fun _ => hz
  rw [nhds_prod_eq] at hp
  obtain ⟨c,hc,he⟩ := (scale_pos.and (hp.curry.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,hc,he⟩

theorem temporal : ∃ (ℓ : R4 →L[ℝ] ℝ) (L : ℝ), 0 < L ∧ ∀ᶠ y in 𝓝 q, TemporalCone D ℓ L y := by
  obtain ⟨c,hc,he⟩ := h.time_shell
  refine ⟨D.g q (D.T q),c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [he] with y hy
  intro v hv
  have hn : v ≠ 0 := by
    intro hz
    have hbad := hv.2
    simp [hz] at hbad
  have hp := norm_pos_iff.mpr hn
  have hu : ‖v‖⁻¹ • (-v) ∈ sphere (0 : R4) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      norm_neg,inv_mul_cancel₀ hp.ne']
  have hh := hy _ hu (timelike_smul hv (inv_pos.mpr hp))
  rw [map_smul,map_neg,smul_eq_mul,mul_neg,neg_neg,inv_mul_eq_div,lt_div_iff₀ hp] at hh
  refine ⟨(mul_pos hc hp).trans hh,?_⟩
  rw [inv_mul_eq_div,le_div_iff₀ hc,mul_comm]
  exact hh.le

end CoordinateData.RegularAt
end Vacuum.Global
