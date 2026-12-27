module

public import Vacuum.Global.TemporalCone

/-!
# A small rescaled derivative at a hypothetical centre endpoint (MS-R2)

We differentiate the time coordinate of the image ray directly. The
singular coefficient in the resulting scalar inequality comes only
from the source tilt margin. This avoids choosing a parallel frame and
estimating its matrix inverse along the centre.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- Raw timelike cone margin and small coordinate connection on the
positive ray t ↦ t r. Its physical future direction is −r. -/
structure AxisAt (A : CoordinateData) (r : R4) (ρ t : ℝ) : Prop where
  cone : ∀ u, ‖u‖ ≤ ρ → A.timelike (t • r) (-(r + u))
  connection : 4 * t * ‖A.Γ (t • r) r r‖ ≤ ρ

theorem temporal_trace_bound {Γ : Symbol4} {V : R4} {ℓ : R4 →L[ℝ] ℝ} {C L : ℝ}
    (hD : ‖Γ‖ ≤ C) (hu : ‖V‖ ≤ L * ℓ V) :
    ℓ (Γ V V) ≤ ‖ℓ‖ * C * L ^ 2 * (ℓ V) ^ 2 := by
  have hn : ℓ (Γ V V) ≤ ‖ℓ‖ * ‖Γ V V‖ := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (Γ V V))
  apply le_trans hn
  apply le_trans (mul_le_mul_of_nonneg_left (Γ.le_opNorm₂ V V) (norm_nonneg ℓ))
  have hb := mul_le_mul hD (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (sq_nonneg _) ((norm_nonneg Γ).trans hD)
  linarith only [mul_le_mul_of_nonneg_left hb (norm_nonneg ℓ)]

theorem source_acc_tilt {t w a b c C : ℝ} (ht : 0 < t)
    (hs : |4*t*c| ≤ w) (htr : b ≤ C * w ^ 2) (he : a+b = c) :
    0 ≤ 4 * t * a + w + 4 * t * C * w ^2 := by
  rw [← he] at hs
  linarith only [(abs_le.mp hs).1,mul_le_mul_of_nonneg_left htr ht.le]

namespace AxisAt
variable {A D : CoordinateData} {r : R4} {ρ t C L : ℝ} {Φ : R4 → R4}
  {ℓ : R4 →L[ℝ] ℝ} (h : AxisAt A r ρ t)
  (hj : IsometryJet A D Φ (t • r)) (hc : TemporalCone D ℓ L (Φ (t • r)))
include h hj hc

theorem tilted {u : R4} (hu : ‖u‖ ≤ ρ) :
    0 < ℓ (fderiv ℝ Φ (t • r) (r + u)) ∧
    ‖fderiv ℝ Φ (t • r) (r + u)‖ ≤ L * ℓ (fderiv ℝ Φ (t • r) (r + u)) := by
  apply hc
  rw [← map_neg]
  exact hj.timelike_push (h.cone _ hu)

theorem tilted_bound {u : R4} (hu : ‖u‖ ≤ ρ) :
    |ℓ (fderiv ℝ Φ (t • r) u)| ≤ ℓ (fderiv ℝ Φ (t • r) r) ∧
    ‖fderiv ℝ Φ (t • r) u‖ ≤ L * ℓ (fderiv ℝ Φ (t • r) r) := by
  let J := fderiv ℝ Φ (t • r)
  obtain ⟨hp,hp'⟩ := h.tilted hj hc hu
  obtain ⟨hm,hm'⟩ := h.tilted hj hc (u := -u) (by rwa [norm_neg])
  simp only [map_add,map_neg] at hp hm hp' hm'
  have hn := norm_sub_le (J r + J u) (J r + -J u)
  rw [show J r + J u - (J r + -J u) = (2 : ℝ) • J u by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  dsimp only [J] at hn
  rw [abs_le]
  exact ⟨by constructor <;> linarith only [hp,hm],by linarith only [hp',hm',hn]⟩

theorem norm_bound (hρ : 0 < ρ) (hL : 0 < L) :
    ‖fderiv ℝ Φ (t • r)‖ ≤ (L / ρ) * ℓ (fderiv ℝ Φ (t • r) r) := by
  have hh := (h.tilted hj hc (u := 0) (by simpa using hρ.le)).1
  rw [add_zero] at hh
  apply ContinuousLinearMap.opNorm_le_bound' _ (by positivity)
  intro u hne
  have hu := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hne)
  have hp := div_pos hρ hu
  have hk : ‖(ρ / ‖u‖) • u‖ ≤ ρ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,div_mul_cancel₀ _ hu.ne']
  have hb := (h.tilted_bound hj hc hk).2
  rw [map_smul,norm_smul,Real.norm_of_nonneg hp.le] at hb
  rw [← mul_le_mul_iff_right₀ hp]
  exact hb.trans (le_of_eq (by field_simp))

theorem speed (hρ : 0 < ρ) (ht : 0 < t) (hD : ‖D.Γ (Φ (t • r))‖ ≤ C) :
    CentreSpeed (fun s : ℝ => ℓ (Φ (s • r)))
      (fun s : ℝ => ℓ (fderiv ℝ Φ (s • r) r)) (‖ℓ‖ * C * L ^ 2) t := by
  have hh := h.tilted hj hc (u := 0) (by simpa using hρ.le)
  rw [add_zero] at hh
  have hd : HasDerivAt (fun s : ℝ => s • r) r t := by
    simpa using (hasDerivAt_id' t).smul_const r
  have hV := hj.deriv.comp_hasDerivAt (f := fun s : ℝ => s • r) t hd
  have hB := hj.J_deriv.comp_hasDerivAt (f := fun s : ℝ => s • r) t hd
  have hw := HasDerivAt.clm_apply (F := R4) (G := R4) hB (hasDerivAt_const t r)
  simp only [map_zero,add_zero] at hw
  have hV' := ℓ.hasFDerivAt.comp_hasDerivAt (f := Φ ∘ fun s : ℝ => s • r) t hV
  have hw' := ℓ.hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => fderiv ℝ Φ (s • r) r) t hw
  refine ⟨hh.1,hV',_,hw',?_⟩
  have hsmall : ‖(4 * t) • A.Γ (t • r) r r‖ ≤ ρ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact h.connection
  have hs := (h.tilted_bound hj hc hsmall).1
  rw [map_smul,map_smul,smul_eq_mul] at hs
  have htr := temporal_trace_bound (Γ := D.Γ (Φ (t • r))) (V := fderiv ℝ Φ (t • r) r) (ℓ := ℓ) hD hh.2
  have he := congrArg ℓ (hj.connection r r)
  rw [map_add] at he
  exact source_acc_tilt ht hs htr he

end AxisAt

theorem small_centre_derivative {A D : CoordinateData} {Φ : R4 → R4} {r q : R4} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), AxisAt A r ρ t ∧ IsometryJet A D Φ (t • r))
    (hq : D.RegularAt q) (hlim : Tendsto (fun t : ℝ => Φ (t • r)) (𝓝[>] 0) (𝓝 q)) :
    SmallScale (fun t : ℝ => ‖fderiv ℝ Φ (t • r)‖) := by
  obtain ⟨ℓ,L,hL,hcone⟩ := hq.temporal
  obtain ⟨C,hC⟩ := exists_gt ‖D.Γ q‖
  let U := ‖ℓ‖ * C * L ^ 2
  let w (t : ℝ) := ℓ (fderiv ℝ Φ (t • r) r)
  let s (t : ℝ) := ℓ (Φ (t • r))
  have hm := hlim.eventually hcone
  have hcon : ContinuousAt (fun y => ‖D.Γ y‖) q := ContinuousAt.norm (f := D.Γ) hq.symbol
  have hD := hlim.eventually (hcon.tendsto.eventually (eventually_lt_nhds hC))
  have hb : Tendsto (fun t => U * s t) (𝓝[>] (0 : ℝ)) (𝓝 (U * ℓ q)) :=
    (ℓ.continuous.continuousAt.tendsto.comp hlim).const_mul U
  obtain ⟨b,hb'⟩ := exists_lt (U * ℓ q)
  have hsm : SmallScale w := by
    apply CentreSpeed.small (s := s) (C := U) (L := b)
    filter_upwards [hg,hm,hD,scale_pos,hb.eventually (eventually_gt_nhds hb')] with t ht hc hd hp hs
    exact ⟨ht.1.speed ht.2 hc hρ hp hd.le,hs.le⟩
  apply hsm.of_bound (C := L / ρ)
  filter_upwards [hg,hm] with t ht hc
  exact ⟨norm_nonneg _,ht.1.norm_bound ht.2 hc hρ hL⟩

end Vacuum.Global
