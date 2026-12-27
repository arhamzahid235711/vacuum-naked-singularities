module

public import Vacuum.Analysis.LocalIntegral

/-!
# Loss of square integrability under strong L¹ convergence

Use bounded truncations of the reference norm and an explicit estimate
for each approximant. No subsequence, weak limit, or convergence with a
uniform L² bound is required. In particular the parameter filter need
not be countably generated.
-/

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
namespace Vacuum.Concentration
variable {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
  {f : X → E} {F : ι → X → E} {l : Filter ι}

def clip (n : ℕ) (v : E) : ℝ := min ‖v‖ (n : ℝ)

theorem clip_le (n : ℕ) (v w : E) :
    clip n v ^ 2 ≤ ‖w‖ ^ 2 + (2*n : ℝ) * ‖w-v‖ := by
  have hw := (norm_nonneg w)
  have hn : 0 ≤ clip n v := le_min (norm_nonneg _) (Nat.cast_nonneg _)
  have ha : clip n v ≤ ‖w‖ + ‖w-v‖ := by
    exact (min_le_left _ _).trans (by rw [norm_sub_rev]; linarith [norm_sub_norm_le v w])
  have hb : clip n v ≤ n := min_le_right _ _
  nlinarith [sq_nonneg (clip n v - ‖w‖),mul_le_mul_of_nonneg_left ha hn,
    mul_le_mul_of_nonneg_right hb (norm_nonneg (w-v))]

theorem clip_unbounded [IsFiniteMeasure μ] (hm : AEStronglyMeasurable f μ)
    (h : ¬ Integrable (fun x => ‖f x‖^2) μ) (B : ℝ) :
    ∃ n : ℕ, B < ∫ x, clip n (f x) ^ 2 ∂μ := by
  let g (n : ℕ) (x : X) := clip n (f x) ^ 2
  have hg (n : ℕ) : Integrable (g n) μ := by
    refine (integrable_const ((n : ℝ)^2)).mono'
      ((hm.norm.inf aestronglyMeasurable_const).pow 2) <| .of_forall fun x => ?_
    dsimp [g,clip]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (norm_nonneg _) (Nat.cast_nonneg _)) (min_le_right _ _) 2
  have ht : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ⊤ := by
    by_contra hlt
    exact h ⟨hm.norm.pow 2,(hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ => sq_nonneg _)).2 (lt_top_iff_ne_top.mpr hlt)⟩
  have conv : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop (𝓝 ⊤) := by
    rw [← ht]
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n; exact (hg n).aemeasurable.ennreal_ofReal
    · refine .of_forall fun x a b hab => ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (le_min (norm_nonneg _) (Nat.cast_nonneg _))
        (min_le_min le_rfl (Nat.cast_le.mpr hab)) 2
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨m,hm'⟩ := exists_nat_ge ‖f x‖
      filter_upwards [eventually_ge_atTop m] with n hn
      simp [g,clip,min_eq_left (hm'.trans (Nat.cast_le.mpr hn))]
  obtain ⟨n,hn⟩ := (conv.eventually (eventually_gt_nhds
    (ENNReal.ofReal_lt_top (r := B)))).exists
  rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (.of_forall fun _ => sq_nonneg _)] at hn
  exact ⟨n,lt_of_not_ge fun hle => hn.not_ge (ENNReal.ofReal_le_ofReal hle)⟩

/-- Divergence in the real-valued norm convention. The approximants
are genuinely square integrable, so the real integrals are faithful. -/
theorem square_diverges [IsFiniteMeasure μ] (hm : AEStronglyMeasurable f μ)
    (h : ¬ Integrable (fun x => ‖f x‖^2) μ)
    (hi : ∀ᶠ i in l, Integrable (fun x => ‖F i x‖^2) μ)
    (hl : ∀ ε > (0:ℝ), ∀ᶠ i in l, Integrable (fun x => ‖F i x - f x‖) μ ∧
           (∫ x, ‖F i x - f x‖ ∂μ) < ε) :
    Tendsto (fun i => ∫ x, ‖F i x‖^2 ∂μ) l atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨n,hn⟩ := clip_unbounded hm h (B+1)
  have hn' : 0 < (2*n+1:ℝ) := by positivity
  filter_upwards [hi,hl _ (inv_pos.mpr hn')] with i hi' he
  have hδ := (mul_lt_mul_of_pos_left he.2 hn')
  rw [mul_inv_cancel₀ hn'.ne'] at hδ
  have hd : 0 ≤ ∫ x, ‖F i x - f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  let u (x : X) := ‖F i x‖^2 + (2*n:ℝ)*‖F i x - f x‖
  have hu : Integrable u μ := hi'.add (he.1.const_mul _)
  have hb (x : X) : clip n (f x)^2 ≤ u x := clip_le n _ _
  have hc : Integrable (fun x => clip n (f x)^2) μ := hu.mono'
    ((hm.norm.inf aestronglyMeasurable_const).pow 2) (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb x)
  have hv := hn.trans_le (integral_mono hc hu hb)
  unfold u at hv
  rw [integral_add hi' (he.1.const_mul _),integral_const_mul] at hv
  linarith only [hv,hδ,hd]

end Vacuum.Concentration
