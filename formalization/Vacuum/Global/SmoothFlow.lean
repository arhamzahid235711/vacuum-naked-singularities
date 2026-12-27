module

public import Vacuum.Global.PathImplicit
public import Vacuum.Global.GeodesicUnique

/-!
# C^k dependence of the ordinary local flow on time and initial data

The path equation constructs normalized trajectories with variable
time scale. Uniqueness on a common interval compares every trajectory
to a rescaled trajectory of a fixed positive duration.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Vacuum.Global.Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    {V : Set E} {K : ℝ≥0} {x : E} {k : ℕ}

theorem scaled_lip (h : LipschitzOnWith K f V) (s : ℝ) :
    LipschitzOnWith (‖s‖₊ * K) (fun y => s • f y) V := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,NNReal.coe_mul,coe_nnNorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.dist_le_mul _ hx _ hy) (norm_nonneg _)

def Scaled (f : E → E) (V : Set E) (x : E) (s : ℝ) (α : ℝ → E) : Prop :=
  α 0 = x ∧ ∀ t ∈ Ioo (-2:ℝ) 2, α t ∈ V ∧ HasDerivAt α (s • f (α t)) t

theorem Scaled.endpoint {α β : ℝ → E} {s δ : ℝ} (hK : LipschitzOnWith K f V)
    (hα : Scaled f V x s α) (hβ : Scaled f V x δ β) (hδ : 0 < δ) (hs : |s| ≤ δ) :
    α 1 = β (s/δ) := by
  let r := s / δ
  have hr : |r| ≤ 1 := by
    rw [show r = s/δ from rfl,abs_div,abs_of_pos hδ,div_le_iff₀ hδ,one_mul]
    exact hs
  have hseg (t) (ht : t ∈ Icc (0:ℝ) 1) : t * r ∈ Ioo (-2:ℝ) 2 := by
    have h : |t*r| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hr
    exact abs_lt.mp (h.trans_lt (by norm_num))
  let g (t : ℝ) := β (t*r)
  have hg (t) (ht : t ∈ Icc (0:ℝ) 1) :
      g t ∈ V ∧ HasDerivWithinAt g (s • f (g t)) (Icc 0 1) t := by
    obtain ⟨hm,hd⟩ := hβ.2 _ (hseg _ ht)
    refine ⟨hm,?_⟩
    have h' := hd.scomp t ((hasDerivAt_id' t).mul_const r)
    rw [one_mul,smul_smul,show r * δ = s from div_mul_cancel₀ _ hδ.ne'] at h'
    exact h'.hasDerivWithinAt
  have ha (t) (ht : t ∈ Icc (0:ℝ) 1) :
      α t ∈ V ∧ HasDerivWithinAt α (s • f (α t)) (Icc 0 1) t := by
    obtain ⟨hm,hd⟩ := hα.2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨hm,hd.hasDerivWithinAt⟩
  have he := (ode_endpoints (scaled_lip hK s) zero_le_one ha hg).mp
    (show α 0 = g 0 by simp [g,hα.1,hβ.1])
  simpa [g,r] using he

variable [CompleteSpace E]

/-- Ordinary local flow germ. -/
structure Flow (k : ℕ) (f : E → E) (x : E) (F : ℝ × E → E) : Prop where
  regular : ContDiffAt ℝ k F (0,x)
  initial : ∀ᶠ y in 𝓝 x, F (0,y) = y
  deriv : ∀ᶠ p in 𝓝 ((0:ℝ),x), HasDerivAt (fun t => F (t,p.2)) (f (F p)) p.1
theorem smooth_flow (hf : ContDiffAt ℝ k f x) (hk : k ≠ 0) :
    ∃ F, Flow k f x F := by
  obtain ⟨u,hu,h₀,hp⟩ := banach_flow hf hk
  have h₁ : ContDiffAt ℝ 1 f x := hf.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  obtain ⟨K,V,hV,hK⟩ := h₁.exists_lipschitzOnWith
  let α (s : ℝ) (y : E) := u (s,y) ∘ cut
  have ht : Tendsto u (𝓝 ((0:ℝ),x)) (𝓝 (ContinuousMap.const Window x)) :=
    h₀ ▸ hu.continuousAt.tendsto
  have hnear : ∀ᶠ p in 𝓝 ((0:ℝ),x), Scaled f V p.2 p.1 (α p.1 p.2) := by
    have hv : ∀ᶠ w in 𝓝 (ContinuousMap.const Window x), ∀ t, w t ∈ V :=
      tube (P := fun y => y ∈ V) fun _ => hV
    filter_upwards [hp,ht.eventually hv] with p hs h'
    exact ⟨hs.1,fun t h => ⟨h' _,hs.2 t h⟩⟩
  obtain ⟨A,hA,U,hU,hsub⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hA
  have hsol (s : ℝ) (hs : |s| ≤ δ) (y : E) (hy : y ∈ U) :
      Scaled f V y s (α s y) :=
    hsub (show (s,y) ∈ A ×ˢ U from ⟨hb (by simpa [Metric.mem_closedBall,Real.dist_eq]),hy⟩)
  let F (p : ℝ × E) := α p.1 p.2 1
  have heq (s : ℝ) (hs : |s| ≤ δ) (y : E) (hy : y ∈ U) :
      F (s,y) = α δ y (s/δ) :=
    Scaled.endpoint hK (hsol s hs y hy) (hsol δ (abs_of_pos hδ).le y hy) hδ hs
  refine ⟨F,?_,?_,?_⟩
  · exact (ContinuousMap.evalCLM ℝ (M := E) (cut 1)).contDiff.contDiffAt.comp _ hu
  · filter_upwards [hU] with y hy
    rw [heq 0 (by simpa using hδ.le) y hy,zero_div]
    exact (hsol δ (abs_of_pos hδ).le y hy).1
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) hU] with p h
  obtain ⟨hs,hy⟩ := h
  have hps : |p.1| < δ := abs_lt.mpr hs
  have hr : p.1 / δ ∈ Ioo (-2:ℝ) 2 := by
    apply abs_lt.mp
    rw [abs_div,abs_of_pos hδ,div_lt_iff₀ hδ]
    linarith
  have hd := ((hsol δ (abs_of_pos hδ).le p.2 hy).2 _ hr).2.scomp
    p.1 ((hasDerivAt_id' p.1).div_const δ)
  rw [smul_smul,div_mul_cancel₀ 1 hδ.ne',one_smul,← heq _ hps.le _ hy] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht'
  exact heq _ (abs_lt.mpr ht').le _ hy

end Vacuum.Global.Paths
