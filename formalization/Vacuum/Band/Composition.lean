module

public import Vacuum.Band.Pair

/-!
# Nonlinear operations on fields with one singular derivative

Regularity of the operation is tested on the compact limiting
image. No global extension of an inverse or square root is used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Band

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {K : Set X} {A B L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
    {f g : ℝ × X → E} {F G : ι → ℝ × X → E} {u : ℝ × X → V} {U : ι → ℝ × X → V}

variable {φ : E → V} {n : ℕ}

theorem GraphLimit.along (h : GraphLimit l K A L σ d c F f)
    (hφ : ∀ z ∈ cylinder K, ContDiffAt ℝ n φ (f z)) :
    ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ n φ (F i z) := by
  let O := {y | ContDiffAt ℝ n φ y}
  have ho : IsOpen O := isOpen_iff_mem_nhds.mpr
    (fun _ hy => ContDiffAt.eventually (show ContDiffAt ℝ n φ _ from hy) (by simp))
  have hi : MapsTo f (cylinder K) O := fun _ hz => hφ _ hz
  obtain ⟨δ,hδ,hr⟩ := ((isCompact_Icc.prod h.compact).image_of_continuousOn
    h.ref.cont).exists_thickening_subset_open ho hi.image_subset
  filter_upwards [tendstoUniformlyOn_iff.mp h.uniform _ hδ] with i hi z hz
  exact hr (mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hz,
    (dist_comm _ _).trans_lt (hi z hz)⟩)

theorem PowerBound.post (h : PowerBound K A L σ c f)
    (hφ : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 φ (f z))
    (hb : 0 ≤ B) (hc : ∀ z ∈ cylinder K, ‖fderiv ℝ φ (f z)‖ ≤ B) :
    PowerBound K (B*A) L σ c (φ ∘ f) := by
  refine ⟨h.convex,mul_nonneg hb h.nonneg,h.lip,h.pos,h.subunit,h.graph,
    fun z hz => (hφ _ hz).continuousAt.comp_continuousWithinAt (h.cont _ hz),
    fun z hz hn => ((hφ _ hz).differentiableAt (by simp)).comp z (h.classical z hz hn),?_⟩
  intro z hz hn
  rw [fderiv_comp _ ((hφ _ hz).differentiableAt (by simp)) (h.classical z hz hn),mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hc _ hz) (h.bound _ hz hn) (norm_nonneg _) hb)


theorem GraphLimit.post [NeBot l] (h : GraphLimit l K A L σ d c F f)
    (hφ : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 φ (f z)) :
    ∃ B, GraphLimit l K B L σ d c (fun i => φ ∘ F i) (φ ∘ f) := by
  have hk : IsCompact (cylinder K) := isCompact_Icc.prod h.compact
  have ha : ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ 1 φ (F i z) := by
    simpa using h.along (n := 1) (φ := φ) (by simpa using hφ)
  have hq := Geometry.compact_composition hk h.uniform h.ref.cont (fderiv ℝ φ)
    (fun z hz => (hφ _ hz).continuousAt_fderiv (by simp))
  have hd : ContinuousOn (fun z => fderiv ℝ φ (f z)) (cylinder K) := fun z hz =>
    ((hφ _ hz).continuousAt_fderiv (by simp)).comp_continuousWithinAt (h.ref.cont _ hz)
  obtain ⟨R,hr,hb,hB⟩ := range_bound hk hd hq
  refine ⟨R*A,h.compact,h.ref.post hφ hr.le hb,?_,?_,h.shift,?_,?_⟩
  · filter_upwards [h.app,ha,hB] with i hi hu hv
    exact hi.post hu hr.le hv
  · filter_upwards [h.smooth,ha] with i hi hu z hz
    exact (hu z hz).comp z (hi _ hz)
  · exact fun _ _ => (Geometry.compact_composition hk h.uniform h.ref.cont φ
      (fun _ hz => (hφ _ hz).continuousAt)).mono fun _ hz => hz.1
  intro r hr
  let T := {z ∈ cylinder K | r ≤ dist z.1 (c z.2)}
  have ht : IsCompact T := Clock.closed_away h.compact h.ref.graph h.ref.lip r
  have hs : T ⊆ cylinder K := fun _ hz => hz.1
  have hh := h.derivative r hr
  have hu := Geometry.compact_composition ht (uniform_pair (hq.mono hs) hh)
    ((hd.mono hs).prodMk (hh.continuousOn (h.regular.mono fun _ hi => hi.mono hs).frequently))
    (fun v => v.1.comp v.2) (fun _ _ => (continuous_fst.clm_comp continuous_snd).continuousAt)
  apply (hu.congr_right (g := fderiv ℝ (φ ∘ f)) ?_).congr
  · filter_upwards [h.smooth,ha] with i hi hu z hz
    exact (fderiv_comp _ ((hu z hz.1).differentiableAt (by simp))
      ((hi z hz.1).differentiableAt (by simp))).symm
  · intro z hz
    exact (fderiv_comp _ ((hφ z hz.1).differentiableAt (by simp))
      (h.ref.classical z hz.1 (dist_pos.mp (hr.trans_le hz.2)))).symm

end Vacuum.Band
