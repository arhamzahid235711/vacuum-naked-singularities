module

public import Vacuum.Analysis.LocalIntegral

/-!
# Conservation on an angular cylinder

Use colatitude and azimuth, with the area density included in the
unknown and both fluxes. The colatitude flux must agree at the poles
(in the application it vanishes there). The azimuthal flux is periodic.
Differentiation is required only off the poles and the meridian seam.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough.Polar

abbrev Point := ℝ × ℝ

def box := Icc 0 Real.pi ×ˢ Icc 0 (2*Real.pi)
def inside := Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi)
def cyl := (volume.restrict (Icc 0 Real.pi)).prod (volume.restrict (Icc 0 (2*Real.pi)))

theorem closed_box : cyl = (volume.prod volume).restrict box := Measure.prod_restrict _ _
theorem open_box : cyl = (volume.prod volume).restrict inside := by
  unfold inside cyl
  rw [← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 2*Real.pi))]

theorem contained : inside ⊆ box :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem ae : ∀ᵐ x ∂cyl, x ∈ inside := by
  rw [open_box]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

theorem compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

instance cyl_finite : IsFiniteMeasure cyl := by
  rw [closed_box]
  exact ⟨by simpa using compact.measure_lt_top (μ := volume.prod volume)⟩

theorem finite {f : Point → ℝ} (hf : ContinuousOn f box) : Integrable f cyl := by
  rw [closed_box]
  exact hf.integrableOn_compact compact

theorem interior_ae {b : ℝ} : ∀ᵐ x ∂volume.restrict (Icc 0 b), x ∈ Ioo 0 b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem line {b : ℝ} (hb : 0 ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f (g x) x) :
    (∫ x in Icc 0 b, g x) = f b - f 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hf hd
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le hb]

theorem flux_x {f g : Point → ℝ} (hf : ContinuousOn f box) (hg : ContinuousOn g box)
    (hd : ∀ p ∈ inside, HasDerivAt (fun x => f (x,p.2)) (g p) p.1)
    (hb : ∀ y ∈ Ioo 0 (2*Real.pi), f (Real.pi,y) = f (0,y)) :
    (∫ p, g p ∂cyl) = 0 := by
  rw [cyl,integral_prod_symm _ (finite hg)]
  apply integral_eq_zero_of_ae
  filter_upwards [interior_ae] with y hy
  have hm : MapsTo (fun x => (x,y)) (Icc 0 Real.pi) box :=
    fun _ hx => ⟨hx,Ioo_subset_Icc_self hy⟩
  have hc : Continuous (fun x : ℝ => (x,y)) := by fun_prop
  exact (line Real.pi_pos.le (hf.comp hc.continuousOn hm) (hg.comp hc.continuousOn hm)
     (fun x hx => hd (x,y) ⟨hx,hy⟩)).trans (sub_eq_zero.mpr (hb y hy))

theorem flux_y {f g : Point → ℝ} (hf : ContinuousOn f box) (hg : ContinuousOn g box)
    (hd : ∀ p ∈ inside, HasDerivAt (fun y => f (p.1,y)) (g p) p.2)
    (hb : ∀ x ∈ Ioo 0 Real.pi, f (x,2*Real.pi) = f (x,0)) :
    (∫ p, g p ∂cyl) = 0 := by
  rw [cyl,integral_prod _ (finite hg)]
  apply integral_eq_zero_of_ae
  filter_upwards [interior_ae] with x hx
  have hm : MapsTo (fun y => (x,y)) (Icc 0 (2*Real.pi)) box :=
    fun _ hy => ⟨Ioo_subset_Icc_self hx,hy⟩
  have hc : Continuous (fun y : ℝ => (x,y)) := by fun_prop
  exact (line (by positivity : 0 ≤ 2*Real.pi)
     (hf.comp hc.continuousOn hm) (hg.comp hc.continuousOn hm)
     (fun y hy => hd (x,y) ⟨hx,hy⟩)).trans (sub_eq_zero.mpr (hb x hx))

def slab (b : ℝ) := Icc 0 b ×ˢ box

theorem at_time {b : ℝ} {f : ℝ → Point → ℝ} (hf : ContinuousOn (Function.uncurry f) (slab b))
    {t : ℝ} (ht : t ∈ Icc 0 b) : ContinuousOn (f t) box :=
  hf.comp (show Continuous (fun p : Point => (t,p)) from by fun_prop).continuousOn
    (fun _ hp => ⟨ht,hp⟩)

/-- Conservation of the angular integral by integration first in time.
No differentiation under an integral sign. -/
theorem total {b : ℝ} (hb : 0 ≤ b) {f g : ℝ → Point → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (slab b))
    (hg : ContinuousOn (Function.uncurry g) (slab b))
    (hd : ∀ t ∈ Ioo 0 b, ∀ p ∈ inside, HasDerivAt (fun s => f s p) (g t p) t)
    (hz : ∀ t ∈ Ioo 0 b, (∫ p, g t p ∂cyl) = 0) :
    (∫ p, f b p ∂cyl) = ∫ p, f 0 p ∂cyl := by
  have hi : Integrable (Function.uncurry g) ((volume.restrict (Icc 0 b)).prod cyl) := by
    rw [closed_box,Measure.prod_restrict]
    exact hg.integrableOn_compact (isCompact_Icc.prod compact)
  have he : ∀ᵐ p ∂cyl, (∫ t in Icc 0 b, g t p) = f b p - f 0 p := by
    filter_upwards [ae] with p hp
    have hm : MapsTo (fun t => (t,p)) (Icc 0 b) (slab b) :=
      fun _ ht => ⟨ht,contained hp⟩
    have hc : Continuous (fun t : ℝ => (t,p)) := by fun_prop
    exact line hb (hf.comp hc.continuousOn hm) (hg.comp hc.continuousOn hm)
      (fun t ht => hd t ht p hp)
  rw [← sub_eq_zero, ← integral_sub (finite (at_time hf (right_mem_Icc.mpr hb)))
    (finite (at_time hf (left_mem_Icc.mpr hb))), ← integral_congr_ae he,
    ← integral_integral_swap hi]
  exact integral_eq_zero_of_ae (interior_ae.mono hz)

end Vacuum.Rough.Polar
