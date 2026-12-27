module

public import Vacuum.Geometry.TubeAxes
import Mathlib.Tactic.Positivity

/-! Smooth postcomposition of two nearby finite jets. Reference
values lie in a compact set inside the domain. Uniform constants
come from the compact lifted graph. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric
open scoped Topology ContDiff
universe u

variable {X E F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n m : ℕ} {x : X} {f g : X → E} {h : X → F}
  {A B C : ℝ}

theorem Near.congr {p q : X → E} (h : Near n f g x A)
    (hp : f =ᶠ[𝓝 x] p) (hq : g =ᶠ[𝓝 x] q) : Near n p q x A :=
  ⟨h.ref.congr_of_eventuallyEq hq.symm,h.error.congr (hp.sub hq)⟩

def chain (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (G : E → F)
    (z : E × (X →L[ℝ] E)) := (G z.1,(fderiv ℝ G z.1).comp z.2)

variable {H : E → F} {U K : Set E}

theorem chain_seed (hh : ContDiffAt ℝ ∞ H (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    chain X H ∘ Flow.seed f =ᶠ[𝓝 x] Flow.seed (H ∘ f) := by
  have he : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H (f y) :=
    hf.continuousAt.eventually (((hh.of_le (show 1 ≤ ∞ by simp)).eventually
      (by simp)).mono (fun _ h => h.differentiableAt one_ne_zero))
  filter_upwards [he,(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy hz
  exact Prod.ext rfl (fderiv_comp y hy (hz.differentiableAt one_ne_zero)).symm

theorem chain_regular (h : Regular U H) :
    Regular (U ×ˢ (univ : Set (X →L[ℝ] E))) (chain X H) := by
  intro z hz
  have hh := h z.1 hz.1
  exact (hh.comp z contDiffAt_fst).prodMk (((hh.fderiv_right (by simp)).comp z
    contDiffAt_fst).clm_comp contDiffAt_snd)

theorem post_rate [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (n : ℕ) (B : ℝ) (hk : IsCompact K) (hu : IsOpen U) (hi : K ⊆ U) (hh : Regular U H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {f g : X → E} {x A}, g x ∈ K →
      Size n g x B → Near n f g x A → A ≤ δ → Near n (H ∘ f) (H ∘ g) x (C*A) := by
  induction n generalizing E F with
  | zero =>
    obtain ⟨r,hr,hr'⟩ := hk.exists_cthickening_subset_open hu hi
    obtain ⟨C,hC,hc⟩ := compact_size 1 hk.cthickening (fun _ hx => hh _ (hr' hx))
    refine ⟨r,C,hr,hC,?_⟩
    intro f g x A hg hs hn ha
    have hx : f x ∈ closedBall (g x) r := hn.value.trans ha
    have hv := closedBall_subset_cthickening hg r
    have hv' := hv.trans hr'
    have h₁ := (hh _ (hi hg)).comp x hs.smooth
    have h₂ := (hh _ (hv' hx)).comp x hn.smooth
    refine ⟨h₁,Size.zero (h₂.sub h₁) ?_⟩
    apply ((convex_closedBall (g x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun _ hx => (hh _ (hv' hx)).differentiableAt (by simp))
      (fun _ hx => (hc _ (hv hx)).derivative.value) (mem_closedBall_self hr.le) hx).trans
    exact mul_le_mul_of_nonneg_left hn.error.value hC
  | succ n ih =>
    let V := K ×ˢ closedBall (0 : X →L[ℝ] E) B
    have hv : IsCompact V := hk.prod (isCompact_closedBall _ _)
    have hm : V ⊆ U ×ˢ (univ : Set (X →L[ℝ] E)) := fun _ hx => ⟨hi hx.1,mem_univ _⟩
    obtain ⟨δ,C,hδ,hC,hc⟩ := ih hv (hu.prod isOpen_univ) hm (chain_regular hh)
    obtain ⟨r,hr,hr'⟩ := hk.exists_cthickening_subset_open hu hi
    refine ⟨min r δ,C,lt_min hr hδ,hC,?_⟩
    intro f g x A hg hs hn ha
    have hx : f x ∈ closedBall (g x) r := hn.value.trans (ha.trans (min_le_left ..))
    have hu' := hr' (closedBall_subset_cthickening hg _ hx)
    have he : Flow.seed g x ∈ V :=
      ⟨hg,by change dist (fderiv ℝ g x) 0 ≤ B; rw [dist_zero_right]; exact hs.derivative.value⟩
    have ht := hc he hs.seed (seed_near hn) (ha.trans (min_le_right ..))
    exact Near.from_seed (ht.congr (chain_seed (hh _ hu') hn.smooth)
      (chain_seed (hh _ (hi hg)) hs.smooth))

end Vacuum.Geometry.Transport
