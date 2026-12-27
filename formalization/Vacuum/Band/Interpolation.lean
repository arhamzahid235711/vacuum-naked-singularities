module

public import Vacuum.Band.Cylinder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interpolation on a product chart

The local modulus may be valid only below a fixed radius. The conclusion
controls every pair in the closed chart, with a vanishing seminorm of
the difference at each strictly smaller positive exponent.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology

namespace Vacuum.Band

variable {ι B V : Type*} [PseudoMetricSpace B] [NormedAddCommGroup V]
  {S : Set B} {A r σ β : ℝ} {g : B → V} {G : ι → B → V} {l : Filter ι}

/-- The common modulus is required only for close pairs. -/
def LocalPower (S : Set B) (A r σ : ℝ) (g : B → V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r → dist (g x) (g y) ≤ A * dist x y ^ σ

/-- Convergence in the full Hölder norm, written with uniform
two-point inequalities to avoid choosing extensions outside a chart. -/
def StrongHolder (l : Filter ι) (S : Set B) (β : ℝ) (G : ι → B → V)
    (g : B → V) : Prop :=
  TendstoUniformlyOn G g l S ∧ ∀ ε > (0 : ℝ), ∀ᶠ i in l,
    ∀ x ∈ S, ∀ y ∈ S,
      ‖(G i x - g x) - (G i y - g y)‖ ≤ ε * dist x y ^ β

theorem small_radius {C ε : ℝ} (hr : 0 < r) (hs : 0 < σ) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ r ∧ C * h ^ σ < ε := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs' := (ht.rpow_const (p := σ) (.inr hs.le)).const_mul C
  rw [Real.zero_rpow hs.ne',mul_zero] at hs'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  exact (hp.and ((ht.eventually (eventually_le_nhds hr)).and
    (hs'.eventually (eventually_lt_nhds he)))).exists


theorem interpolate (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β) (hs : β < σ)
    (hg : LocalPower S A r σ g) (hG : ∀ᶠ i in l, LocalPower S A r σ (G i))
    (hu : TendstoUniformlyOn G g l S) : StrongHolder l S β G g := by
  refine ⟨hu,fun ε he => ?_⟩
  obtain ⟨h,hp,hh,hc⟩ := small_radius (C := 2*A) hr (sub_pos.mpr hs) he
  filter_upwards [hG,tendstoUniformlyOn_iff.mp hu (ε * h ^ β / 2) (by positivity)]
    with i hi hi'
  intro x hx y hy
  rw [← dist_eq_norm]
  rcases le_total (dist x y) h with hxy | hxy
  · have hxy' := hxy.trans hh
    refine (dist_sub_sub_le _ _ _ _).trans
      ((add_le_add (hi x hx y hy hxy') (hg x hx y hy hxy')).trans ?_)
    rw [← two_mul, ← mul_assoc]
    rcases (show 0 ≤ dist x y from dist_nonneg).eq_or_lt with hd|hd
    · simp [← hd,Real.zero_rpow hβ.ne',Real.zero_rpow (hβ.trans hs).ne']
    have eq : dist x y ^ σ = dist x y ^ (σ - β) * dist x y ^ β := by
      rw [← Real.rpow_add hd, sub_add_cancel]
    rw [eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hxy (sub_nonneg.mpr hs.le))
        (by positivity)).trans hc.le) (by positivity)
  rw [dist_eq_norm]
  apply (norm_sub_le _ _).trans
  rw [← dist_eq_norm, ← dist_eq_norm,dist_comm (G i x),dist_comm (G i y)]
  exact (add_le_add (hi' x hx).le (hi' y hy).le).trans
    (by linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hxy hβ.le) he.le])


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {L : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {F : ℝ × X → V} {J : ι → ℝ × X → V}

/-- All observations in this hypothesis take place on fixed closed
subsets separated from the limiting graph. -/
def OffGraph (l : Filter ι) (K : Set X) (c : X → ℝ)
    (J : ι → ℝ × X → V) (F : ℝ × X → V) : Prop :=
  ∀ h > (0 : ℝ), TendstoUniformlyOn J F l
    {z ∈ cylinder K | h ≤ dist z.1 (c z.2)}

variable [NormedSpace ℝ V]

theorem PowerBound.localPower (h : PowerBound K A L σ c F) :
    LocalPower (cylinder K) (PowerBound.modulus A L σ) (1/2/(L + 1)) σ F := by
  have hL := h.lip
  intro z hz w hw hr
  exact h.joint hz hw ((le_div_iff₀' (by positivity : 0 < L + 1)).mp hr)

/-- The graphs of the approximants need not agree with the limiting
one. Even their convergence is unnecessary for this first-jet step. -/
theorem PowerBound.uniform (h : PowerBound K A L σ c F)
    (hi : ∀ᶠ i in l, PowerBound K A L σ (d i) (J i))
    (ho : OffGraph l K c J F) : TendstoUniformlyOn J F l (cylinder K) := by
  have hA := h.nonneg
  have hs := h.pos
  apply tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨r,hr,hr',he'⟩ := small_radius
    (C := 4 * (A / σ) * 2 ^ σ) (by norm_num : (0 : ℝ) < 1/2) hs
    (half_pos he)
  filter_upwards [hi,tendstoUniformlyOn_iff.mp (ho r hr) _ (half_pos he)] with i hi' ha
  rintro ⟨u,x⟩ hz
  obtain ⟨v,hv,hvc,hvu⟩ := PowerBound.detour hz.1 (c x) hr.le hr'
  have hor := ha (v,x) ⟨⟨hv,hz.2⟩,hvc⟩
  have hle := (dist_triangle4_right _ _ _ _).trans
    (add_le_add (add_le_add (h.along hz.2 hz.1 hv) (hi'.along hz.2 hz.1 hv)) hor.le)
  refine hle.trans_lt ?_
  have hw := Real.rpow_le_rpow dist_nonneg hvu hs.le
  rw [Real.mul_rpow (by norm_num) hr.le] at hw
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ A / σ by positivity)]

theorem PowerBound.strong (h : PowerBound K A L σ c F)
    (hi : ∀ᶠ i in l, PowerBound K A L σ (d i) (J i))
    (ho : OffGraph l K c J F) (hb : 0 < β) (hs : β < σ) :
    StrongHolder l (cylinder K) β J F := by
  have hL := h.lip
  have hA := h.nonneg
  have hp := h.pos
  exact interpolate (by positivity) (by unfold modulus; positivity) hb hs h.localPower
    (hi.mono fun _ hf => hf.localPower) (h.uniform hi ho)

end Vacuum.Band
