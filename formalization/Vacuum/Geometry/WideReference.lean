module

public import Vacuum.Geometry.WedgeFaces
public import Vacuum.Geometry.RecoveryExample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Nonvacuity on the whole signed ratio band. The same flat solution
realizes all orders, interface conditions and mixed norms. Both
pieces have positive physical four-volume.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.RatioBand

open Set MeasureTheory Filter Shell

variable {a b D : ℝ}

theorem smooth (n : ℕ) (ha : -1 ≤ a) (hb : b ≤ 1/3) :
    SmoothPiece spacetime field n (strip a b) := by
  refine ⟨compact a b,?_,fun _ _ => form_regular _ _,?_⟩
  · intro x hx
    obtain ⟨hv,hs,hw⟩ := bounds (subset ha hb hx)
    exact Reference.normalized_wide hv.1 hs hw
  · exact fun _ hx => field_regular (included (subset ha hb hx)).1 _

theorem front_joint (a b : ℝ) :
    Joint spacetime spacetime field field (start a) (stop 0) (start 0) (stop b) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  intro y hy
  let x := liftFace 0 0 y
  have hx : x 0 = 0 := by simp [x,liftFace]
  have hv : x 1 ∈ Icc (1:ℝ) 2 :=
    ⟨hy.1 0,hy.2 0⟩
  have hh : FrontAt spacetime field x := by
    refine ⟨(Reference.normalized hv.1 (by rw [hx]; norm_num)).optical,hx,?_⟩
    apply Eventually.of_forall
    intro z hz i
    fin_cases i <;> simp [field]
  exact ⟨hh,hh,Eventually.of_forall (fun _ _ => ⟨rfl,rfl,fun _ => rfl⟩)⟩

theorem volume_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ full, spacetime.volumeDensity x ≤ D := by
  have hm : full ⊆ spacetime.domain := fun _ hx => (included hx).1
  obtain ⟨D,hD⟩ := (compact _ _).exists_bound_of_continuousOn (spacetime.volumeContinuous hm)
  exact ⟨|D|,abs_nonneg D,fun x hx =>
    (le_abs_self _).trans ((hD x hx).trans (le_abs_self _))⟩

theorem reference_recovery (n : ℕ) (ha : -1 ≤ a) (hb : b ≤ 1/3)
    (hd : ∀ x ∈ full, spacetime.volumeDensity x ≤ D) :
    RecoveryNorms n spacetime field (spacetime.volumeOn (strip a b)) full D 0 := by
  let ν := spacetime.volumeOn (strip a b)
  have hs := (compact a b).measurableSet
  have ht : ∀ᵐ x ∂ν, x ∈ full :=
    (spacetime.volume_mem hs).mono fun _ hx => subset ha hb hx
  have hv : ν ≤ ENNReal.ofReal D • volume := by
    apply (spacetime.volume_bound hs fun x hx => hd x (subset ha hb hx)).trans
    rw [Measure.le_iff]
    intro S _
    simp only [smul_apply,smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self S) _
  have hn : ∀ᵐ x ∂ν, x 0 ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (Wedge.away 0 0))
  have hc : curvatureSum n (W spacetime field) =ᵐ[ν] fun _ => 0 :=
    ht.mono fun _ hx => Reference.curvatureSum_zero n (included hx).1
  have hp : derivativeInput n spacetime field =ᵐ[ν] fun _ => 0 :=
    ht.mono fun _ hx => Reference.derivative_zero n (included hx).1
  apply Reference.extra
  refine ⟨le_rfl,by norm_num,ht,hv,(integrable_zero _ _ _).congr hc.symm,?_,
    (integrable_zero _ _ _).congr hp.symm,?_,fun _ => 0,fun _ _ => 0,?_,?_,?_⟩
  · rw [integral_congr_ae hc]; simp
  · rw [integral_congr_ae hp]; simp
  · simpa using Reference.zero_high
  · simpa using Reference.zero_low
  · filter_upwards [ht,hn] with x hx hu
    exact Reference.low_at n (annulus hx hu)

theorem physical_positive (ha : -1 ≤ a) (hb : b ≤ 1/3) (hab : a < b) :
    0 < spacetime.volumeOn (strip a b) (strip a b) := by
  have hs := (compact a b).measurableSet
  have hd := (smooth 0 ha hb).domain
  have hc : volume.restrict (strip a b) ≪ spacetime.volumeOn (strip a b) := by
    apply withDensity_absolutelyContinuous' (spacetime.volumeMeasurable hs hd)
    filter_upwards [ae_restrict_mem hs] with x hx
    exact (ENNReal.ofReal_pos.mpr (spacetime.volume_pos (hd hx))).ne'
  have hv : 0 < volume (Icc (start a) (stop b)) := by
    rw [Real.volume_Icc_pi]
    refine pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr ?_)).ne')
    fin_cases i <;> norm_num [start,stop,hab]
  have hi : 0 < ∫ _ in strip a b, (1:ℝ) := by
    rw [strip,(range hab.le).integral]
    have hp : 0 < ∫ _ in Icc (start a) (stop b), (1:ℝ) := by
      rw [setIntegral_const,smul_eq_mul,mul_one]
      exact ENNReal.toReal_pos hv.ne' (measure_Icc_lt_top.ne)
    refine hp.trans_le (setIntegral_mono_on continuous_const.integrableOn_Icc
      ((show Continuous (fun x => Wedge.ratio.width x * (1:ℝ)) from
        (continuous_iff_continuousAt.mpr fun _ =>
          (Wedge.ratio.width_diff _).continuousAt).mul continuous_const).integrableOn_Icc)
      measurableSet_Icc ?_)
    intro x hx
    rw [width,mul_one]
    exact hx.1 1
  apply pos_of_ne_zero
  intro he
  have ht := hc he
  rw [Measure.restrict_apply hs,inter_self] at ht
  simp [Measure.real,ht] at hi

theorem realized :
    ∃ D : ℝ, 0 ≤ D ∧ IsCompact full ∧ full ⊆ patch ∧ spacetime.IsVacuum ∧
      0 < spacetime.volumeOn (strip (-1) 0) (strip (-1) 0) ∧
      0 < spacetime.volumeOn (strip 0 (1/3)) (strip 0 (1/3)) ∧
      Joint spacetime spacetime field field (start (-1)) (stop 0) (start 0) (stop (1/3)) ∧
      ∀ n, SmoothPiece spacetime field n (strip (-1) 0) ∧
        SmoothPiece spacetime field n (strip 0 (1/3)) ∧
        RecoveryNorms n spacetime field (spacetime.volumeOn (strip (-1) 0)) full D 0 ∧
        RecoveryNorms n spacetime field (spacetime.volumeOn (strip 0 (1/3))) full D 0 := by
  obtain ⟨D,hD,hd⟩ := volume_bound
  exact ⟨D,hD,compact _ _,included,vacuum,
    physical_positive le_rfl (by norm_num) (by norm_num),
    physical_positive (by norm_num) le_rfl (by norm_num),front_joint _ _,
    fun n => ⟨smooth n le_rfl (by norm_num),smooth n (by norm_num) le_rfl,
      reference_recovery n le_rfl (by norm_num) hd,reference_recovery n (by norm_num) le_rfl hd⟩⟩

end Vacuum.Geometry.Spin.Spherical.Calc.RatioBand
