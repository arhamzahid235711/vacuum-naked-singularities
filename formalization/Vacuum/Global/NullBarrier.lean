module

public import Vacuum.Global.DefiningFunction

/-!
# A uniform one-sided inequality on a compact marked portion

All constants here may depend on the chosen smooth repair. Time levels
used to exclude the vertex are also free to depend on the starting
point of the geodesic.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.CompactRegion
variable (L : CompactRegion)

/-- Compactness converts a continuous covector bound to a temporal
estimate for every future null tangent. -/
theorem covector_bound {u : R4 → R4 →L[ℝ] ℝ} (hu : ContinuousOn u L.K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ L.K, ∀ v, L.D.null x v →
      -u x v ≤ B * fderiv ℝ L.T x v := by
  obtain ⟨K,hK⟩ := L.compact.bddAbove_image hu.norm
  obtain ⟨C,hC,hv⟩ := L.control
  have hp : 0 ≤ max 0 K := le_max_left _ _
  refine ⟨max 0 K * C,mul_nonneg hp hC.le,?_⟩
  intro x hx v hn
  have h' : ‖u x‖ ≤ max 0 K := (hK (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  rw [mul_assoc]
  exact (neg_le_abs _).trans ((congrArg id (Real.norm_eq_abs _).symm).trans_le
    (((u x).le_opNorm v).trans (mul_le_mul h' (hv x hx _ hn).1 (norm_nonneg _) hp)))

theorem normal_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ L.K, ∀ v, L.D.null x v →
    -L.D.g x (L.D.T x) v ≤ B * fderiv ℝ L.T x v := by
  apply L.covector_bound (u := fun x => L.D.g x (L.D.T x))
  exact fun x hx => ((L.levi x hx).metric.clm_apply (L.levi x hx).time).continuousWithinAt

theorem past_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ L.K, ∀ v, L.D.null x v →
    -fderiv ℝ L.m x v ≤ B * fderiv ℝ L.T x v := by
  apply L.covector_bound (u := fderiv ℝ L.m)
  exact fun x hx => ((L.past x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt

def PastBound (H : ℝ) (y : R4) : Prop :=
  0 < L.m y → ∀ v, L.D.null y v →
    -H * L.m y * fderiv ℝ L.T y v ≤ fderiv ℝ L.m y v

variable {L} {x : R4}

theorem PastBound.mono {a b : ℝ} (h : L.PastBound a x) (hx : x ∈ L.K)
    (hab : a ≤ b) : L.PastBound b x := by
  intro hm v hv
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) hm.le)
    (L.temporal _ hx _ hv).le).trans (h hm v hv)

theorem NullEdge.near (h : L.NullEdge x) (hx : x ∈ L.K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ y in 𝓝[L.K] x, L.PastBound H y := by
  obtain ⟨B,hB,hb⟩ := L.normal_bound
  obtain ⟨b,hb',he⟩ := h.linear_error
  let d := -L.D.g x (L.D.T x) (h.Y x)/2
  have hd : 0 < d := half_pos (neg_pos.mpr h.future)
  have hcont := ((L.levi x hx).metric.clm_apply (L.levi x hx).time).clm_apply h.reg_Y.continuousAt
  have hneg : L.D.g x (L.D.T x) (h.Y x) < -d := by unfold d; linarith only [h.future]
  refine ⟨b/d*B,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,h.dual.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds,(hcont.eventually (eventually_lt_nhds hneg)).filter_mono
      nhdsWithin_le_nhds] with y hy hh he' hyt
  intro hm v hv
  let a := b/d * L.m y
  have ha : 0 ≤ a := by unfold a; positivity
  have heq : a*d = b*L.m y := by unfold a; field_simp
  have hq : L.D.g y (h.Y y) (h.Y y) ≤ 2*a*d := by
    exact (he' hy hm).trans (by linarith only [heq,mul_nonneg ha hd.le])
  have hle := (L.levi _ hy).signature.near_causal_pair (L.levi _ hy).orient
    ha hd hyt.le hq hv.1.le hv.2
  replace hle := hle.trans (mul_le_mul_of_nonneg_left (hb _ hy _ hv) ha)
  rw [hh hy] at hle
  unfold a at hle
  linarith only [hle]

theorem away_edge (hx : x ∈ L.K) (hne : L.m x ≠ 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ y in 𝓝[L.K] x, L.PastBound H y := by
  rcases hne.lt_or_gt with hneg|hpos
  · refine ⟨0,le_rfl,?_⟩
    filter_upwards [((L.past _ hx).continuousAt.eventually
      (eventually_lt_nhds hneg)).filter_mono nhdsWithin_le_nhds] with y hy
    exact fun hm => (hy.not_ge hm.le).elim
  obtain ⟨B,hB,hb⟩ := L.past_bound
  let d := L.m x/2
  have hd : 0 < d := half_pos hpos
  refine ⟨B/d,div_nonneg hB hd.le,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,((L.past _ hx).continuousAt.eventually
    (eventually_gt_nhds (half_lt_self hpos))).filter_mono nhdsWithin_le_nhds] with y hy he
  intro _ v hv
  have hlow : B ≤ B / d * L.m y := by
    calc
      _ = B / d * d := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he.le (div_nonneg hB hd.le)
  linarith only [hb _ hy _ hv,mul_le_mul_of_nonneg_right hlow (L.temporal _ hy _ hv).le]

theorem barrier (he : ∀ x ∈ L.K, L.m x = 0 → Nonempty (L.NullEdge x)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ L.K, L.PastBound H x := by
  have h : ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ L.K, x ∈ L.K → L.PastBound H x := by
    refine L.compact.induction_on
      (p := fun U => ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ U, x ∈ L.K → L.PastBound H x)
      ⟨0,le_rfl,fun _ h => h.elim⟩ ?_ ?_ ?_
    · rintro U V hsub ⟨H,hH,h⟩
      exact ⟨H,hH,fun _ hx => h _ (hsub hx)⟩
    · rintro U V ⟨a,ha,h⟩ ⟨b,hb,h'⟩
      refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
      intro x hx hk
      rcases hx with hu|hv
      · exact (h _ hu hk).mono hk (le_max_left _ _)
      exact (h' _ hv hk).mono hk (le_max_right _ _)
    intro x hx
    obtain ⟨H,hH,h⟩ := show ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ y in 𝓝[L.K] x, L.PastBound H y by
      by_cases hz : L.m x = 0
      · obtain ⟨h⟩ := he x hx hz
        exact h.near hx
      exact away_edge hx hz
    exact ⟨_,h,H,hH,fun _ hy _ => hy⟩
  obtain ⟨H,hH,h⟩ := h
  exact ⟨H,hH,fun _ hx => h _ hx hx⟩

end Vacuum.Global.CompactRegion
