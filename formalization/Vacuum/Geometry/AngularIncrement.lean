module

public import Vacuum.Geometry.AngularWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Variation of the pure angular size on 1≤v≤2. Keep the exact
coefficient 2 on the initial squared size to sum physical increments
of the shifted front under dyadic dilations. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc Shell Complex
open scoped Topology

variable {F : Scalar} {v : ℝ} {z : Point} {n : ℕ}

theorem travel_clock (z : Point) (v : ℝ) :
    HasDerivAt (fun t => place 0 t z) (axis 1) v := by
  have hh := travel_derivative 0 z v
  rw [show travel 0 z = fun t => place 0 t z by funext; simp [travel]] at hh
  simpa [along] using hh

theorem clock_derivative {w : List Slot} (hw : w.length ≤ n)
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) F (place 0 v z)) :
    HasDerivAt (fun t => iter w F (place 0 t z)) (iter w (du 1 F) (place 0 v z)) v := by
  have hh := (iter_diff w hf (by omega)).hasFDerivAt.comp_hasDerivAt v (travel_clock z v)
  rw [← iter_du 1 w (hf.of_le (Nat.cast_le.mpr (Nat.succ_le_succ hw)))]
  exact hh

theorem clock_increment {w : List Slot} (hw : w.length ≤ n) (hv : v ∈ doubled)
    (hf : ∀ t ∈ doubled, ContDiffAt ℝ (↑(n+1:ℕ)) F (place 0 t z)) :
    normSq (iter w F (place 0 v z)) ≤ 2 * normSq (iter w F (place 0 1 z)) +
      2 * (∫ t in doubled, sumSq n (du 1 F) (place 0 t z)) := by
  let g (t : ℝ) := iter w (du 1 F) (place 0 t z)
  let f (t : ℝ) := iter w F (place 0 t z)
  have hd (t : ℝ) (ht : t ∈ doubled) : HasDerivAt f (g t) t :=
    clock_derivative hw (hf _ ht)
  have hh : Icc 1 v ⊆ doubled := Icc_subset_Icc_right hv.2
  have hg : ContinuousOn g doubled := fun t ht =>
    ((iter_reg w (du_reg (hf _ ht) 1) (n:=0) (by simpa using hw)).continuousAt.comp (f:=fun r => place 0 r z)
      (travel_clock z t).continuousAt).continuousWithinAt
  have he : ContinuousOn (Primitive.energy 0 g) doubled := by
    unfold Primitive.energy
    simp only [Real.rpow_zero,one_mul]
    exact hg.norm.pow _
  have ht := Primitive.weighted (f:=f) (g:=g) (σ:=0) (C:=1)
    zero_le_one hv.1 zero_lt_one
    (fun t h => (hd t (hh h)).continuousAt.continuousWithinAt)
    (fun t h => hd t (hh (Ioo_subset_Icc_self h)))
    ((hg.mono hh).integrableOn_compact isCompact_Icc)
    ((he.mono hh).integrableOn_compact isCompact_Icc)
    (by simp)
    (by simp [Real.volume_real_Icc]; linarith [hv.2])
  rw [one_mul] at ht
  have hy : ContinuousOn (fun t => sumSq n (du 1 F) (place 0 t z)) doubled := fun t h =>
    ((sumSq_cont (du_reg (hf _ h) 1)).comp (f:=fun r => place 0 r z) (travel_clock z t).continuousAt).continuousWithinAt
  have hle : (∫ t in Icc 1 v, Primitive.energy 0 g t) ≤
      ∫ t in doubled, sumSq n (du 1 F) (place 0 t z) := by
    refine le_trans ?_ (setIntegral_mono_set (hy.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun _ => sumSq_nonneg ..) (Eventually.of_forall hh))
    apply setIntegral_mono_on ((he.mono hh).integrableOn_compact isCompact_Icc)
      ((hy.mono hh).integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro t _
    rw [Primitive.energy,Real.rpow_zero,one_mul,← normSq_eq_norm_sq]
    exact sumSq_ge hw _ _
  have hq := norm_add (f 1) (f v - f 1)
  rw [add_sub_cancel, normSq_eq_norm_sq (f v - f 1)] at hq
  exact hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.trans hle) (by norm_num)))

theorem angular_increment (hv : v ∈ doubled)
    (hf : ∀ t ∈ doubled, ContDiffAt ℝ (↑(n+1:ℕ)) F (place 0 t z)) :
    cutSq n F (place 0 v z) ≤ 2 * cutSq n F (place 0 1 z) +
      (cutWords n).card * (2 * ∫ t in doubled, sumSq n (du 1 F) (place 0 t z)) := by
  refine (Finset.sum_le_sum (s:=cutWords n)
    (fun w hw => clock_increment (cutWords_mem hw).1 hv hf)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]; rfl

end Vacuum.Geometry.Spin.Spherical.Round
