module

public import Vacuum.Geometry.AnnularMeasure
public import Vacuum.Geometry.AngularVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Close the low-order parts of both recovery norm hypotheses from
the actual high-order measurements. Physical-volume integrability,
the frame-density comparison, the mixed curvature envelope and the
pointwise curvature bounds are derived here for the whole signed strip.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell
open scoped Topology

variable {n : ℕ} {S : Set Vec} {M : Lorentz} {E : Tetrad} {a b B : ℝ}

theorem SmoothPiece.high_Bm (h : SmoothPiece M E n S) :
    IntegrableOn (angularSum n (Bm M E)) S := by
  apply ContinuousOn.integrableOn_compact h.compact
  intro x hx
  have hb : ContDiffAt ℝ (↑(n+1:ℕ)) (Bm M E) x := (h.reserve hx).entry_regular .Bm
  exact ((sumSq_cont (du_reg hb 2)).add (sumSq_cont (du_reg hb 3))).continuousWithinAt

theorem SmoothPiece.annular_chart (h : SmoothPiece M E n (RatioBand.strip a b))
    (hv : M.IsVacuum) (hf : ∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E 0 z = axis 0) :
    ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y := by
  intro y hy hn
  have hd := h.entry_domain (fun _ hx => (strip_iff.mp hx).1.2) .Bm
  exact ⟨h.chart _ hy,hd.annulus _ hy hn,hv,h.high _ hy,h.frame_high _ hy,hf _ hy⟩

theorem SmoothPiece.annular_density (h : SmoothPiece M E n (RatioBand.strip a b))
    (hr : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y)
    (ha : -1 ≤ a) (hb : b ≤ 1/3)
    (hg : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → geometrySum (low n) M E y ≤ (1/32)^2) :
    ∀ᵐ x ∂volume.restrict (RatioBand.strip a b),
      1/64 ≤ M.volumeDensity x ∧ M.volumeDensity x ≤ 256 := by
  filter_upwards [ae_restrict_mem h.compact.measurableSet,ae_restrict_of_ae (Wedge.away 0 0)]
    with x hx hu
  have hs : GeometrySmall (low n) M E x (1/32) :=
    ⟨(hr _ hx hu).annulus,by norm_num,hg _ hx hu⟩
  exact ⟨hs.density_lower (h.chart _ hx) (RatioBand.subset ha hb hx),
    hs.density_upper (h.chart _ hx)⟩

theorem SmoothPiece.physical_recovery (h : SmoothPiece M E n (RatioBand.strip a b))
    (hr : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y)
    (ha : -1 ≤ a) (hb : b ≤ 1/3) {η : ℝ} (hη : 0 ≤ η) (hs : η ≤ 1/32)
    (hc : (∫ x in RatioBand.strip a b, curvatureSum n (W M E) x) ≤ B^2)
    (hi : (∫ x in RatioBand.strip a b, angularSum n (Bm M E) x) ≤ B^2)
    (ht : 256*B^2 ≤ η^2)
    (hg : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → geometrySum (low n) M E y ≤ η^2)
    (hl : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → weightedLow (low n) (W M E) y ≤ η^2)
    (hm : Attains (RatioBand.strip a b)
      (fun x => geometrySum n M E x + angularSum n (Cbar M E) x) (η^2))
    (hF : 2*(slabCost (low n)*B^2) ≤ η^2) (hk : low n + 3 ≤ n) (hab : a ≤ b) :
    RecoveryNorms n M E (M.volumeOn (RatioBand.strip a b)) RatioBand.full 256 η := by
  have hd := h.annular_density hr ha hb
    (fun y hy hu => (hg y hy hu).trans (pow_le_pow_left₀ hη hs _))
  have he := hd.mono fun _ hh => hh.2
  have hn : ∀ᵐ x ∂volume.restrict (RatioBand.strip a b), x ∈ RatioBand.strip a b ∧ x 0 ≠ 0 :=
    (ae_restrict_mem h.compact.measurableSet).and (ae_restrict_of_ae (Wedge.away 0 0))
  obtain ⟨h₁,h₂⟩ := annular_integral h.compact h.domain he h.curvature_finite
    (hn.mono fun _ hh => curvatureSum_nonneg _ _ (hr _ hh.1 hh.2).annulus) hc
  obtain ⟨h₃,h₄⟩ := annular_integral h.compact h.domain he h.high_Bm
    (Eventually.of_forall fun _ => angularSum_nonneg ..) hi
  have hu := M.volume_mem h.compact.measurableSet
  refine ⟨hη,hu.mono (fun _ hx => RatioBand.subset ha hb hx),annular_bound he,
    h₁,h₂.trans ht,h₃,h₄.trans ht,?_⟩
  obtain ⟨G,hG,hg'⟩ := hm
  obtain ⟨F,hf,hf'⟩ := h.extreme_mixed hab hk hc
  refine ⟨G,F,hG,hf.mono hF,?_⟩
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hn,hg'] with x hx hx'
  exact ⟨⟨hr _ hx.1 hx.2,hg _ hx.1 hx.2,
    (le_add_of_nonneg_right (angularSum_nonneg ..)).trans hx',hf' _ hx.1,
    hl _ hx.1 hx.2⟩,hx'⟩

end Vacuum.Geometry.Spin.Spherical.Calc
