module

public import Vacuum.Band.Profile

/-!
# Extracting an optical family from joint profiles

The sky here is the compact angular patch with its subtype topology.
The time derivative defining the shear is taken along the actual
marked parameter, also at the two ends through the chosen extensions.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius

attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band

open Geometry Optical
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {g : ℝ × X → Profile} {c : X → ℝ}

def chartRays (K : Set X) (g : ℝ × X → Profile) : ↥K → Ray :=
  fun x => ray g x.val

def coords (K : Set X) (z : ↥K × ℝ) := (z.2,z.1.val)

omit [NormedSpace ℝ X] in
theorem coords_cont : Continuous (coords K) :=
  continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)
omit [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem coords_maps : MapsTo (coords K) (cyl ↥K) (cylinder K) := fun z hz =>
  ⟨hz.2,z.1.property⟩

structure Section (K : Set X) (c : X → ℝ) (g : ℝ × X → Profile) : Prop where
  normalized : Normalized K g
  differentiable : ∀ z ∈ cylinder K, DifferentiableAt ℝ g z
  continuous : ContinuousOn (fderiv ℝ g) (cylinder K)
  away : ∀ z ∈ cylinder K, z.1 ≠ c z.2 → DifferentiableAt ℝ (fderiv ℝ g) z

namespace Section

theorem second (h : Section K c g) {x : X} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hne : t ≠ c x) :
    HasScreenDerivAt (sdiff (ray g x).C) (radialSecond (hessian g (t,x))) t := by
  apply ray_second _ (h.away (t,x) ⟨Ioo_subset_Icc_self ht,hx⟩ hne)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact h.differentiable _ ⟨Ioo_subset_Icc_self hs,hx⟩

theorem regular (h : Section K c g) (x : ↥K) : (chartRays K g x).Regular := by
  have hz : ∀ t ∈ Ioo (0 : ℝ) 1, (t,x.val) ∈ cylinder K :=
    fun _ ht => ⟨Ioo_subset_Icc_self ht,x.property⟩
  refine ⟨fun _ hs => h.normalized.factor x.property hs,
    fun _ hs => h.normalized.shape x.property hs,
    fun _ ht => h.normalized.det _ (hz _ ht),fun _ ht => h.normalized.positive _ (hz _ ht),
    ?_,fun _ ht => (ray_derivatives (h.differentiable _ (hz _ ht))).2.differentiableAt,?_⟩
  · intro t ht
    have hd := (ray_derivatives (h.differentiable _ (hz t ht))).1
    unfold chartRays
    rwa [hd.sdiff_eq]
  · have hn : ∀ᵐ t ∂volume, t ≠ c x.val := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with t ht ht'
    have hd := h.second x.property ht ht'
    unfold chartRays
    rwa [hd.sdiff_eq]

theorem first_eq (h : Section K c g) :
    EqOn (jets (chartRays K g)) (project ∘ lift g ∘ coords K) (cyl ↥K) :=
  fun _ hz => project_eq (h.differentiable _ (coords_maps hz))

theorem family (h : Section K c g) : Family (chartRays K g) := by
  have hc : ContinuousOn g (cylinder K) :=
    fun z hz => (h.differentiable _ hz).continuousAt.continuousWithinAt
  have hl : ContinuousOn (lift g) (cylinder K) :=
    continuousOn_id.prodMk (hc.prodMk h.continuous)
  exact ⟨h.regular,(project_smooth.continuous.comp_continuousOn
    (hl.comp coords_cont.continuousOn coords_maps)).congr h.first_eq,
    fun x t ht => h.normalized.positive (t,x.val) ⟨ht,x.property⟩⟩

end Section

def shearExtension (g : ℝ × X → Profile) (z : ℝ × X) := opticalShear (lift g z)

theorem Section.shear_eq (h : Section K c g) (x : ↥K) {s : ℝ} (hs : 0 < s) :
    cutShear (chartRays K g x).G s = shearExtension g (compact s,x.val) := by
  have ht := compact_mem hs
  rw [(h.regular x).shear_eq hs,(h.regular x).shear_jet ht]
  change ((1-compact s)^2) • (jets (chartRays K g) (x,compact s)).shearField = _
  rw [h.first_eq (mem_cyl x (Ioo_subset_Icc_self ht))]
  rfl

structure SmoothSection (K : Set X) (g : ℝ × X → Profile) : Prop where
  normalized : Normalized K g
  first : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 g z
  second : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 (fderiv ℝ g) z

namespace SmoothSection

theorem regular (h : SmoothSection K g) (c : X → ℝ) : Section K c g :=
  ⟨h.normalized,fun z hz => (h.first z hz).differentiableAt (by simp),
    fun z hz => ((h.first z hz).continuousAt_fderiv (by simp)).continuousWithinAt,
    fun z hz _ => (h.second z hz).differentiableAt (by simp)⟩

theorem second_eq (h : SmoothSection K g) {t : ℝ} {x : X} (hz : (t,x) ∈ cylinder K) :
    (ray g x).second t = radialSecond (hessian g (t,x)) := by
  have hf := (h.first _ hz).eventually (by simp)
  have ht : Tendsto (fun s => (s,x)) (𝓝 t) (𝓝 (t,x)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (ray_second ((ht.eventually hf).mono
    (fun _ h => h.differentiableAt (by simp))) ((h.second _ hz).differentiableAt
      (by simp))).sdiff_eq

theorem seconds_cont (h : SmoothSection K g) :
    ContinuousOn (seconds (chartRays K g)) (cyl ↥K) := by
  have hc : ContinuousOn (hessian g) (cylinder K) :=
    fun z hz => ((h.second z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hr : Continuous (radialSecond (X := X)) :=
    ((continuous_id.clm_apply continuous_const).clm_apply continuous_const).snd.fst
  refine (hr.comp_continuousOn (hc.comp coords_cont.continuousOn coords_maps)).congr ?_
  exact fun _ hz => h.second_eq (coords_maps hz)

end SmoothSection
end Vacuum.Band
