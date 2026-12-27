module

public import Vacuum.Geometry.SobolevAngles
public import Vacuum.Geometry.RoundTileUpgrade
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The third Sobolev direction is ∂v at fixed s=u/v. Its u derivative
is s∂u = v⁻¹(u∂u), so the bound is independent of s on either side.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc

abbrev doubled := Icc (1:ℝ) 2

def travel (s : ℝ) (z : Point) (v : ℝ) := place (s*v) v z

def along (s : ℝ) : Vec := s • axis 0 + axis 1

variable {s v : ℝ} {f : Scalar} {n k : ℕ} {z : Point}

theorem travel_derivative (s : ℝ) (z : Point) (v : ℝ) :
    HasDerivAt (travel s z) (along s) v := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [travel,place,along]
  · simpa using (hasDerivAt_id' v).const_mul s
  all_goals first | exact hasDerivAt_const .. | exact hasDerivAt_id' ..

theorem travel_unit (s : ℝ) (z : Point) (hv : v ∈ doubled) :
    UnitDirection (travel s z v) (along s) := by
  have hp : 0 < v := zero_lt_one.trans_le hv.1
  refine ⟨0,1,v⁻¹,1,by rw [abs_of_pos (inv_pos.mpr hp)]; exact inv_le_one_of_one_le₀ hv.1,
    by norm_num,?_⟩
  simp [conormal,travel,place,along,smul_smul]
  congr 2
  field_simp

def slabCost (k : ℕ) := oneCost k * angularCost (k+1)

theorem slabCost_nonneg (k : ℕ) : 0 ≤ slabCost k :=
  mul_nonneg (oneCost_nonneg _) (angularCost_nonneg _)

theorem travel_sobolev (hf : ∀ t ∈ doubled, ContDiffAt ℝ n f (travel s z t))
    (hk : k < n) (hv : v ∈ doubled) :
    sumSq k f (travel s z v) ≤ oneCost k * ∫ t in doubled, sumSq n f (travel s z t) :=
  path_sobolev (fun t _ => travel_derivative s z t)
    (fun _ h => travel_unit s z h) hf (by norm_num) hv hk

theorem ratio_sobolev (hf : ∀ t ∈ doubled, ∀ y ∈ disk, ContDiffAt ℝ n f (travel s y t))
    (hk : k+3 ≤ n) (hv : v ∈ doubled) (hz : z ∈ disk)
    {P : ℝ → ℝ} (hi : IntegrableOn P doubled)
    (hh : ∀ᵐ t ∂volume.restrict doubled, slice (s*t) t (sumSq n f) ≤ P t) :
    sumSq k f (travel s z v) ≤ slabCost k * ∫ t in doubled, P t := by
  have ht (t : ℝ) (h : t ∈ doubled) := (hf t h z hz).of_le
    (Nat.cast_le.mpr (show k+1 ≤ n by omega))
  apply (travel_sobolev ht (Nat.lt_succ_self k) hv).trans
  rw [slabCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (oneCost_nonneg k)
  rw [← integral_const_mul]
  have hj : IntegrableOn (fun t => sumSq (k+1) f (travel s z t)) doubled :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun t h =>
      ((sumSq_cont (ht _ h)).comp (travel_derivative s z t).continuousAt).continuousWithinAt
  apply integral_mono_ae hj (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hh] with t h he
  exact (angular_sobolev (u:=s*t) (v:=t) (k:=k+1) (hf _ h) (by omega) hz).trans
    (mul_le_mul_of_nonneg_left he (angularCost_nonneg _))

end Vacuum.Geometry.Spin.Spherical.Round
