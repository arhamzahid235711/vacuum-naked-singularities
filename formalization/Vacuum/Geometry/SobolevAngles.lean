module

public import Vacuum.Geometry.SobolevPath
public import Vacuum.Geometry.RoundTileMass
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Ordered angular derivatives to a genuine pointwise estimate on the two measured squares. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc

abbrev side := Icc (-1:ℝ) 1

variable {F : Point → ℝ} {r s u v : ℝ} {f : Scalar} {n k : ℕ} {z : Point}

theorem square_point (hr : r ∈ side) (hs : s ∈ side) : ![r,s] ∈ disk := by
  constructor <;> intro i <;> fin_cases i
  · exact hr.1
  · exact hs.1
  · exact hr.2
  · exact hs.2

theorem square_integral (hi : IntegrableOn F disk) :
    IntegrableOn (fun r => ∫ s in side, F ![r,s]) side ∧
    (∫ z in disk, F z) = ∫ r in side, ∫ s in side, F ![r,s] := by
  have he : MeasurableEquiv.finTwoArrow ⁻¹' (side ×ˢ side) = disk := by
    ext z
    constructor
    · intro h
      have hz : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl
      exact hz ▸ square_point h.1 h.2
    · exact fun h => ⟨⟨h.1 0,h.2 0⟩,⟨h.1 1,h.2 1⟩⟩
  have hm := ((volume_preserving_finTwoArrow ℝ).restrict_preimage
    (measurableSet_Icc.prod measurableSet_Icc) (s:=side ×ˢ side)).symm
  rw [he,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at hm
  have ht := (hm.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr hi
  refine ⟨ht.integral_prod_left,?_⟩
  exact (hm.integral_comp' F).symm.trans (integral_prod _ ht)

theorem place_first (u v s r : ℝ) :
    HasDerivAt (fun t => place u v ![t,s]) (axis 2) r := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [place] <;> first | exact hasDerivAt_const .. | exact hasDerivAt_id' ..

theorem place_second (u v r s : ℝ) :
    HasDerivAt (fun t => place u v ![r,t]) (axis 3) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [place] <;> first | exact hasDerivAt_const .. | exact hasDerivAt_id' ..

theorem unit_axis (x : Vec) (i : Slot) (hi : i ≠ 0) : UnitDirection x (axis i) :=
  ⟨i,i,1,0,by norm_num,by norm_num,by simp [conormal,hi]⟩

def angularCost (k : ℕ) := oneCost k * oneCost (k+1)

theorem angularCost_nonneg (k : ℕ) : 0 ≤ angularCost k :=
  mul_nonneg (oneCost_nonneg _) (oneCost_nonneg _)

theorem squares_sobolev (hf : ∀ z ∈ disk, ContDiffAt ℝ n f (place u v z))
    (hk : k+2 ≤ n) (hr : r ∈ side) (hs : s ∈ side) :
    sumSq k f (place u v ![r,s]) ≤ angularCost k * slice u v (sumSq n f) := by
  have ht (y : ℝ) (hy : y ∈ side) := (hf _ (square_point hy hs)).of_le
    (Nat.cast_le.mpr (show k+1 ≤ n by omega))
  have hu := path_sobolev (fun t _ => place_first u v s t)
    (fun _ _ => unit_axis _ _ (by decide)) ht (by norm_num) hr (Nat.lt_succ_self k)
  have hi : IntegrableOn (fun z => sumSq n f (place u v z)) disk :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun z hz =>
      ((sumSq_cont (hf _ hz)).comp (place_regular u v z 1).continuousAt).continuousWithinAt
  obtain ⟨hI,he⟩ := square_integral hi
  apply hu.trans
  rw [angularCost,mul_assoc,slice,he]
  apply mul_le_mul_of_nonneg_left _ (oneCost_nonneg k)
  rw [← integral_const_mul]
  have hj : IntegrableOn (fun t => sumSq (k+1) f (place u v ![t,s])) side :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun z hz =>
      ((sumSq_cont (ht _ hz)).comp (f:=fun t => place u v ![t,s]) (place_first u v s z).continuousAt).continuousWithinAt
  apply setIntegral_mono_on hj (hI.const_mul _) measurableSet_Icc
  intro t ht'
  exact path_sobolev (fun y _ => place_second u v t y)
    (fun _ _ => unit_axis _ _ (by decide)) (fun _ hy => hf _ (square_point ht' hy))
    (by norm_num) hs (show k+1 < n by omega)

theorem angular_sobolev (hf : ∀ z ∈ disk, ContDiffAt ℝ n f (place u v z))
    (hk : k+2 ≤ n) (hz : z ∈ disk) :
    sumSq k f (place u v z) ≤ angularCost k * slice u v (sumSq n f) := by
  have he : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl
  have hh := squares_sobolev hf hk (r:=z 0) (s:=z 1) ⟨hz.1 _,hz.2 _⟩ ⟨hz.1 _,hz.2 _⟩
  rwa [he] at hh

end Vacuum.Geometry.Spin.Spherical.Round
