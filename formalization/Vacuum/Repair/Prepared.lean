module

public import Vacuum.Repair.Polish

/-!
# Preparation of a smooth input at each filling radius
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {a L ε d α : ℝ} {D E : Data}

lemma Weighted.eq_zero {f : Scalar} (h : Weighted m α d a 0 f) : f = 0 := by
  funext x
  have hh := h.value x
  rw [zero_mul] at hh
  exact abs_nonpos_iff.mp hh

lemma Data.Bound.eq_zero (h : Data.Bound m α d a 0 D) : D = 0 := by
  apply Data.ext <;> intro i j
  · exact (h.g i j).eq_zero
  exact (h.K i j).eq_zero

lemma Data.polish_flat (t : ℝ) : Data.polish t Data.flat = Data.flat := by
  apply Data.ext <;> intro i j <;> funext x <;>
    simp only [Data.met,Data.curv,Data.polish,Data.self_sub,Data.met_zero,Data.curv_zero,
      mollify_zero,Pi.zero_apply,add_zero] <;> rfl

lemma Data.eq_of_sub_zero (he : D-E = 0) : D = E := by
  apply Data.ext <;> intro i j
  · exact sub_eq_zero.mp (show D.met i j-E.met i j = 0 by rw [← Data.met_sub, he, Data.met_zero])
  exact sub_eq_zero.mp (show D.curv i j-E.curv i j = 0 by rw [← Data.curv_sub, he, Data.curv_zero])

lemma Data.step (D E F : Data) : (D-E)+(E-F) = D-F := by
  apply Data.ext <;> intro i j <;> simp

structure Prepared (m : ℕ) (α d a ε : ℝ) (F E : Data) : Prop where
  regular : E.Smooth
  compact : (E-Data.flat).Compact
  symmetric : ∀ x, E.SymmAt x
  error : Data.Bound m α d a (ε*a^d) (E-F)

theorem Raw.prepare (h : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 ≤ d) :
    ∃ t : ℝ, 0 < t ∧ t < a/10 ∧
      Prepared m α d a ε (Data.fill a L D) (Data.polish t (Data.fill a L D)) := by
  have hr := h.fill_regular ha hL
  have hc := Data.fill_compact h.outer D a
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), Data.Bound m α d a (ε*a^d)
      (Data.polish t (Data.fill a L D)-Data.fill a L D) := by
    rcases h.size.eq_or_lt with hz|hp
    · have hh := h.fill_bound ha hL hα hα'
      rw [← hz,mul_zero] at hh
      rw [Data.eq_of_sub_zero hh.eq_zero,← hz,zero_mul]
      exact .of_forall (fun t => by rw [Data.polish_flat,Data.self_sub]; exact Data.Bound.zero _ _ _ _)
    exact Data.polish_bounds ha hd hα hα' (by positivity) hr hc
  obtain ⟨t,ht,ht',ht''⟩ := (he.and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (gt_mem_nhds (by positivity : (0:ℝ) < a/10))))).exists
  exact ⟨t,ht',ht'',Data.polish_smooth ht' hr,Data.polish_compact ht' hc,
    Data.polish_symmetry (h.fill_symmetric ha) t,ht⟩

def inputCost (m : ℕ) : ℝ := 1 + baseCost m

def defectCost (m : ℕ) (d : ℝ) : ℝ :=
  productCost m 0 * cutCost m * constraintCost m d + sourceCost m d

lemma inputCost_pos (m : ℕ) : 0 < inputCost m := add_pos one_pos (baseCost_pos _)

lemma defectCost_pos (m : ℕ) (d : ℝ) : 0 < defectCost m d :=
  add_pos (mul_pos (mul_pos (productCost_pos _ _) (cutCost_pos _)) (constraintCost_pos _ _))
    (sourceCost_pos _ _)

theorem Prepared.input (h : Prepared m α d a ε (Data.fill a L D) E) (hr : Raw m L ε D)
    (ha : 0 < a) (hL : a ≤ L) (hα : 0 < α) (hα' : α < 1) (hd : 0 ≤ d)
    (hε : inputCost m * ε ≤ 1) : Data.Small m α a (inputCost m * ε) E := by
  have hh := (h.error.core_weaken ha hd).add (hr.fill_bound ha hL hα hα')
  rw [Data.step] at hh
  refine ⟨ha,hε,?_⟩
  rw [inputCost,add_mul,one_mul]
  exact hh

theorem Prepared.defect (h : Prepared m α d a ε (Data.fill a L D) E) (hr : Raw m L ε D)
    (ha : 0 < a) (hL : a ≤ L) (hα : 0 < α) (hα' : α < 1) (hd : 0 ≤ d)
    (hε : inputCost m * ε ≤ 1) :
    Potential.Bound m α (d+2) a (defectCost m d*ε*a^d) (Potential.product (gate L) E.cleared) := by
  have hle : baseCost m*ε ≤ inputCost m*ε :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hr.size
  have hi : Data.Small m α a (inputCost m*ε) (Data.fill a L D) :=
    ⟨ha,hε,(hr.fill_bound ha hL hα hα').mono ha hle⟩
  have hh := (h.input hr ha hL hα hα' hd hε).cleared_lip hi hd h.error
  have hg := (hh.product ha (gate_weighted _ ha hL hα hα')).add
    (hr.defect ha hL hα hα' hd (hle.trans hε))
  rw [← Potential.product_sub,sub_add_cancel] at hg
  exact hg.mono ha (le_of_eq (by unfold defectCost constraintCost; ring))

end Vacuum.Repair
