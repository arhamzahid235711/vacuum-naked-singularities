module

public import Vacuum.Geometry.AnnularGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The recovered hierarchy controls the unweighted coordinate integral
of all the original conormal curvature words with the signed powers.
The explicitly positive damping constant is uniform through the front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Set Filter Shell

variable {a b ε : ℝ} {M : Lorentz} {E : Tetrad} {n : ℕ}

def annularMass (n : ℕ) (a b : ℝ) (M : Lorentz) (E : Tetrad) :=
  ∫ x in RatioBand.strip a b, curvatureSum n (W M E) x

theorem blended_mass (h : SmoothPiece M E n (RatioBand.strip a b))
    (hr : RecoveryNorms n M E (M.volumeOn (RatioBand.strip a b)) RatioBand.full 256 ε)
    (hs : ε ≤ 1/32) :
    (Real.smoothTransition (2/9)/64) * annularMass n a b M E ≤
    rawBulk n M E (blended (M.volumeOn (RatioBand.strip a b))) := by
  have hk := h.compact.measurableSet
  have ha : volume.restrict (RatioBand.strip a b) ≪ M.volumeOn (RatioBand.strip a b) := by
    apply withDensity_absolutelyContinuous' (M.volumeMeasurable hk h.domain)
    filter_upwards [ae_restrict_mem hk] with x hx
    exact (ENNReal.ofReal_pos.mpr (M.volume_pos (h.domain hx))).ne'
  obtain ⟨_,_,_,_,hm⟩ := hr.mixed
  have hv : ∀ᵐ x ∂volume.restrict (RatioBand.strip a b), 1/64 ≤ M.volumeDensity x := by
    filter_upwards [ha.ae_le hm,ha.ae_le hr.region] with x hx hK
    have hg : GeometrySmall (low n) M E x (1/32) := ⟨hx.1.point.annulus,by norm_num,
      hx.1.geom.trans (pow_le_pow_left₀ hr.nonneg hs _)⟩
    exact hg.density_lower hx.1.point.toNormalizedAt hK
  have he := coordinate_integral h.compact h.domain hv h.curvature_finite (ha.ae_le hr.curvature_pos)
  have hh := blended_lower hr.curvature hr.curvature_pos
    ((M.volume_mem hk).mono fun _ hx => unit_mem a b hx)
  apply le_trans _ hh
  exact (mul_le_mul_of_nonneg_left he
    (div_nonneg partition_base.le (by norm_num : (0:ℝ) ≤ 64))).trans_eq (by ring)

theorem blended_estimate (n : ℕ) :
    ∃ δ d A : ℝ, 0 < δ ∧ 0 < d ∧ 0 ≤ A ∧
    ∀ {M : Lorentz} {E : Tetrad} {a b ε : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      RecoveryNorms n M E (M.volumeOn (RatioBand.strip a b)) RatioBand.full 256 ε →
      ε ≤ δ → ∀ C : Cutoff,
      blendedDiv n C a b M E + d*C.μ*annularMass n a b M E ≤ A*ε^4 := by
  have hc := RatioBand.compact (-1) (1/3)
  have hk := RatioBand.included
  obtain ⟨B,hB,hb⟩ := recovered_shell n hc hk (by norm_num : (0:ℝ) ≤ 256)
  obtain ⟨A,hA,ha⟩ := hierarchy_integral n hc hk (by norm_num : (0:ℝ) ≤ 256)
  obtain ⟨H,hH,hh⟩ := comparison_integral n hc hk
  have hp : 0 < B := by linarith
  have ht : 0 < H := by linarith
  have hr := partition_base
  refine ⟨1/32768/B,1/(256*H)*(Real.smoothTransition (2/9)/64),
    A*B^4,by positivity,by positivity,by positivity,?_⟩
  intro M E a b ε h hn he C
  have hv := (le_div_iff₀' hp).mp he
  have hs := hb (hn.thin (blended_le _)) hv
  have hi := (h.hierarchy_integrable C).mono_measure (blended_le _)
  have hj := ha hs C hi
  have hm := C.size.1
  have he' : ε ≤ 1/32 :=
    (le_mul_of_one_le_left hn.nonneg hB).trans (hv.trans (by norm_num))
  have hd := (mul_le_mul_of_nonneg_left (blended_mass h hn he')
    (show 0 ≤ C.μ/(256*H) by positivity)).trans (hh hs C)
  refine le_trans (add_le_add le_rfl (le_trans (le_of_eq ?_) hd)) (hj.trans_eq ?_)
  · ring
  · ring

end Vacuum.Geometry.Spin.Spherical.Round
