module

public import Vacuum.Band.Family

/-!
# Transport of the joint estimates to the marked affine problem

The input concerns profiles on a closed cylinder. The one-dimensional
derivatives, the subcritical tube on the physical generators, and the
Hölder convergence of the actual shear are consequences.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius

attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band
open Geometry Optical

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem radial_norm (H : Hess X Profile) : ‖radialSecond H‖ ≤ ‖H‖ := by
  let v : ℝ × X := (1,0)
  have h1 : ‖v‖ = 1 := by simp [v,Prod.norm_def]
  have h2 : ‖H v v‖ ≤ ‖H‖ := by
    have h3 := (H v).le_opNorm v
    have h4 := H.le_opNorm v
    rw [h1,mul_one] at h3 h4
    exact h3.trans h4
  exact (show ‖(H v v).2.1‖ ≤ ‖(H v v).2‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans
    ((show ‖(H v v).2‖ ≤ ‖H v v‖ by rw [Prod.norm_def (H v v)]; exact le_max_right _ _).trans h2)

variable {ι : Type*} {l : Filter ι} {K : Set X} {A L σ : ℝ}
  {c : X → ℝ} {d : ι → X → ℝ} {g : ℝ × X → Profile} {G : ι → ℝ × X → Profile}

/-- The scalar optical hypotheses of a marked profile. Neither
a uniform first jet nor any affine integral is assumed. -/
structure Profiles (l : Filter ι) (K : Set X) (A L σ : ℝ) (d : ι → X → ℝ)
    (c : X → ℝ) (G : ι → ℝ × X → Profile) (g : ℝ × X → Profile) : Prop where
  estimates : TwoJets l K A L σ d c G g
  normalized : Normalized K g
  members : ∀ i, SmoothSection K (G i)

namespace Profiles

theorem ref (h : Profiles l K A L σ d c G g) : Section K c g :=
  ⟨h.normalized,h.estimates.ref,h.estimates.gradient.ref.cont,
    h.estimates.gradient.ref.classical⟩

theorem limits (h : Profiles l K A L σ d c G g) : Family (chartRays K g) :=
  h.ref.family

theorem approx (h : Profiles l K A L σ d c G g) (i : ι) : Family (chartRays K (G i)) :=
  ((h.members i).regular (d i)).family

theorem uniform (h : Profiles l K A L σ d c G g) :
    TendstoUniformlyOn (fun i => jets (chartRays K (G i))) (jets (chartRays K g)) l (cyl ↥K) := by
  have hm := h.estimates.modulus
  have hu := Geometry.compact_composition hm.compact hm.uniform hm.continuous
    project (fun _ _ => project_smooth.continuous.continuousAt)
  have hh := (hu.comp (coords K)).mono coords_maps
  exact (hh.congr_right h.ref.first_eq.symm).congr
    (Eventually.of_forall fun i => ((h.members i).regular (d i)).first_eq.symm)

theorem shear [FiniteDimensional ℝ X] (h : Profiles l K A L σ d c G g)
    {β : ℝ} (hb : 0 < β) (hs : β < σ) :
    StrongHolder l (cylinder K) β (fun i => shearExtension (G i)) (shearExtension g) :=
  (h.estimates.modulus.post opticalShear_smooth).holder hb hs


def tube (h : Profiles l K A L σ d c G g) :
    Tube l (fun i => chartRays K (G i)) (chartRays K g) σ where
  z i x := d i x.val
  d x := c x.val
  C := A
  R := 1
  positive := h.estimates.gradient.ref.pos
  size := h.estimates.gradient.ref.nonneg
  width := zero_lt_one
  approx := by
    filter_upwards [h.estimates.gradient.app] with i hi x t ht hne _
    have hz : (t,x.val) ∈ cylinder K := ⟨Ioo_subset_Icc_self ht,x.property⟩
    unfold chartRays
    rw [(h.members i).second_eq hz,← Real.dist_eq]
    exact (radial_norm _).trans (hi.bound _ hz hne)
  limit := by
    intro x t ht hne _
    have hz : (t,x.val) ∈ cylinder K := ⟨Ioo_subset_Icc_self ht,x.property⟩
    unfold chartRays Ray.second
    rw [(h.ref.second x.property ht hne).sdiff_eq,← Real.dist_eq]
    exact (radial_norm _).trans (h.estimates.gradient.ref.bound _ hz hne)
  moves := by
    intro r hr
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.estimates.gradient.shift r hr]
      with i hi x
    simpa only [Real.dist_eq,abs_sub_comm (c x.val)] using hi x.val x.property
  away := by
    intro r hr ε he
    have ha := h.estimates.gradient.derivative r hr
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha ε he] with i hi x t ht hf
    have hz : (t,x.val) ∈ cylinder K := ⟨Ioo_subset_Icc_self ht,x.property⟩
    have hn : t ≠ c x.val := sub_ne_zero.mp (abs_pos.mp (hr.trans_le hf))
    have hj := hi (t,x.val) ⟨hz,by simpa [Real.dist_eq] using hf⟩
    rw [dist_comm,dist_eq_norm] at hj
    unfold chartRays
    rw [(h.members i).second_eq hz,Ray.second,(h.ref.second x.property ht hn).sdiff_eq]
    exact (radial_norm (hessian (G i) (t,x.val) - hessian g (t,x.val))).trans hj.le

end Profiles
end Vacuum.Band
