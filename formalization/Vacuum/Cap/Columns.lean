module

public import Vacuum.Cap.Regular
public import Vacuum.Geometry.Curvature
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Recovery of vector, frame and bilinear fields from their physical
scalar components. Limits may be taken at moving points. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Filter Topology Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation of moving maps on moving vectors. -/
theorem eval_limit {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F}
    {v : ℕ → E} {w : E} (hf : Tendsto f atTop (𝓝 g)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => f n (v n)) atTop (𝓝 (g w)) := by
  have h : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.continuousAt.tendsto.comp (hf.prodMk_nhds hv)

/-- Coordinate synthesis. -/
def byColumns (v : Fin 4 → E) : Vec →L[ℝ] E :=
  ∑ i, (coord i).smulRight (v i)

@[simp] theorem column (v : Fin 4 → E) (i : Fin 4) : byColumns v (axis i) = v i := by
  rw [byColumns, sum_apply]
  simp

theorem byColumns_eval (A : Vec →L[ℝ] E) :
    byColumns (fun i => A (axis i)) = A := by
  ext x
  rw [byColumns,sum_apply]
  conv_rhs => rw [← vec_expand x, map_sum]
  simp

theorem column_limit {a : ℕ → Vec →L[ℝ] E} {b : Vec →L[ℝ] E}
    (h : ∀ i, Tendsto (fun n => a n (axis i)) atTop (𝓝 (b (axis i)))) :
    Tendsto a atTop (𝓝 b) := by
  have h' : Tendsto (fun n => byColumns fun i => a n (axis i)) atTop
      (𝓝 (byColumns fun i => b (axis i))) := by
    apply tendsto_finsetSum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Vec E (coord i)).continuous.continuousAt.tendsto.comp
      (h i)
  simpa only [byColumns_eval] using h'

theorem columns_regular {v : Fin 4 → Vec → E} {x : Vec} {n : WithTop ℕ∞}
    (h : ∀ i, ContDiffAt ℝ n (v i) x) :
    ContDiffAt ℝ n (fun z => byColumns (fun i => v i z)) x := by
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.smulRight (h i)

def tensor (v : Fin 4 → Fin 4 → ℝ) : Bilinear :=
  byColumns (fun i => byColumns (v i))

@[simp] theorem tensor_entry (v : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    tensor v (axis i) (axis j) = v i j := by simp [tensor]

theorem tensor_regular {v : Fin 4 → Fin 4 → Vec → ℝ} {x : Vec} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (v i j) x) :
    ContDiffAt ℝ n (fun z => tensor fun i j => v i j z) x := by
  apply columns_regular
  exact fun i => columns_regular (h i)

theorem tensor_limit {a : ℕ → Bilinear} {b : Bilinear}
    (h : ∀ i j, Tendsto (fun n => a n (axis i) (axis j)) atTop (𝓝 (b (axis i) (axis j)))) :
    Tendsto a atTop (𝓝 b) :=
  column_limit fun i => column_limit (h i)

end Vacuum.Cap
