module

public import Vacuum.Repair.SpatialCut

/-!
# The size and support of the cutoff constraint defect
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def baseCost (m : ℕ) : ℝ :=
  max (spareCost (m+2) 0 * fillCost (m+3) 0)
    (spareCost (m+1) 1 * fillCost (m+2) 1)

def constraintCost (m : ℕ) (d : ℝ) := linearCost m d + nonlinearCost m d

def sourceCost (m : ℕ) (d : ℝ) :=
  productCost m 0 * cutCost m * (constraintCost m 0 * baseCost m) * 6^d

lemma baseCost_pos (m : ℕ) : 0 < baseCost m :=
  (mul_pos (zero_lt_one.trans_le (spareCost_one _ le_rfl)) (fillCost_pos _ _)).trans_le
    (le_max_left _ _)

lemma constraintCost_pos (m : ℕ) (d : ℝ) : 0 < constraintCost m d :=
  add_pos (zero_lt_one.trans_le (linearCost_ge _ _)) (zero_lt_one.trans_le (nonlinearCost_ge _ _))

lemma sourceCost_pos (m : ℕ) (d : ℝ) : 0 < sourceCost m d :=
  mul_pos (mul_pos (mul_pos (productCost_pos _ _) (cutCost_pos _))
    (mul_pos (constraintCost_pos _ _) (baseCost_pos _))) (by positivity)

variable {m : ℕ} {a L ε d α : ℝ} {D : Data}

namespace Raw

theorem fill_regular (h : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L) :
    Data.Regular (m+1) (Data.fill a L D - Data.flat) := by
  constructor <;> intro i j
  · rw [Data.fill_g]
    exact contDiff_iff_contDiffAt.mpr (fun x => ((h.g i j).filled ha hL le_rfl h.size x).regular)
  rw [Data.fill_K]
  exact contDiff_iff_contDiffAt.mpr (fun x => ((h.K i j).filled ha hL zero_le_one h.size x).regular)

theorem fill_bound (h : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) :
    Data.Bound m α 0 a (baseCost m * ε) (Data.fill a L D - Data.flat) := by
  constructor <;> intro i j
  · rw [Data.fill_g]
    apply (pointwise_weighted ha le_rfl hα hα' ((h.g i j).filled ha hL le_rfl h.size)).mono ha
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h.size
  rw [Data.fill_K, zero_add]
  apply (pointwise_weighted ha zero_le_one hα hα' ((h.K i j).filled ha hL zero_le_one h.size)).mono ha
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) h.size

theorem support (h : Raw m L ε D) (ha : 0 < a) (x : Space) (hx : 3*a < radius a x) :
    Potential.product (gate L) (Data.fill a L D).cleared x = 0 := by
  change gate L x • (Data.fill a L D).cleared x = 0
  by_cases hh : 5/4*L ≤ ‖x‖
  · rw [gate_outside h.outer hh, zero_smul]
  unfold radius at hx
  have hv := h.vacuum x (by linarith) (by linarith [h.outer])
  rw [(Data.fill_eq ha h.outer D (x := x) (by linarith)
    (by linarith [h.outer])).cleared, (D.clear_iff hv.nonsingular).mpr hv.constraints, smul_zero]

end Raw

lemma Potential.Bound.raise {U : Potential} {b B K : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hB : 0 < B) (h : Bound m α b a K U) (he : ∀ x, B < radius a x → U x = 0) :
    Bound m α (d+b) a (K*(2*B)^d) U :=
  ⟨h.h.raise ha hd hB (fun x hx => congrArg Prod.fst (he x hx)),
   fun i => (h.X i).raise ha hd hB (fun x hx => congrArg (fun u => u.2 i) (he x hx))⟩

theorem Raw.defect (h : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 ≤ d) (hε : baseCost m * ε ≤ 1) :
    Potential.Bound m α (d+2) a (sourceCost m d * ε * a^d)
      (Potential.product (gate L) (Data.fill a L D).cleared) := by
  have hi : Data.Small m α a (baseCost m*ε) (Data.fill a L D) :=
    ⟨ha,hε,h.fill_bound ha hL hα hα'⟩
  have hh := hi.cleared_size.product ha (gate_weighted m ha hL hα hα')
  apply (hh.raise ha hd (by positivity : 0 < 3*a) (h.support ha)).mono ha
  rw [show (2:ℝ)*(3*a) = 6*a by ring,Real.mul_rpow (by norm_num) ha.le]
  exact le_of_eq (by unfold sourceCost constraintCost; ring)

end Vacuum.Repair
