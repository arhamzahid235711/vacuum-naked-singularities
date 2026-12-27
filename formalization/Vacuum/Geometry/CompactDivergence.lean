module

public import Vacuum.Geometry.RecoverySigned
public import Vacuum.Geometry.WedgeGauss
import Mathlib.Tactic.Linarith

/-!
Absolute integrability of the commuted physical divergence on
the actual compact portion of a regularized shell. A rectangular
enclosure is used only for the explicit integrable scalar weight.
No geometric hypotheses are imposed on that enclosure.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter MeasureTheory Shell

structure SmoothPiece (M : Lorentz) (E : Tetrad) (n : ℕ) (S : Set Vec) : Prop where
  compact : IsCompact S
  chart : ∀ x ∈ S, NormalizedAt M E x
  high : ∀ x ∈ S, ContDiffAt ℝ (↑(n+3:ℕ)) M.g x
  frame_high : ∀ x ∈ S, ∀ i, ContDiffAt ℝ (↑(n+2:ℕ)) (E i) x

variable {M : Lorentz} {E : Tetrad} {n k : ℕ} {S : Set Vec} {x : Vec} {J : List Mode}

theorem singular_compact (h : IsCompact S) :
    IntegrableOn (fun x => singular (uv x)) S volume := by
  obtain ⟨B,hB⟩ := h.exists_bound_of_continuousOn (continuous_id (X:=Vec)).continuousOn
  have hle : (fun _ : Fin 4 => -|B|) ≤ fun _ => |B| := fun _ => neg_le_self (abs_nonneg _)
  apply (singular_box hle).mono_set
  intro x hx
  have he (i : Fin 4) : |x i| ≤ |B| :=
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm x i).trans ((hB x hx).trans (le_abs_self _)))
  exact ⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩

namespace SmoothPiece

variable (h : SmoothPiece M E n S)
include h

theorem domain : S ⊆ M.domain := fun _ hx => (h.chart _ hx).here.inside

theorem restrict (hk : k ≤ n) : SmoothPiece M E k S :=
  ⟨h.compact,h.chart,fun y hy => (h.high y hy).of_le (Nat.cast_le.mpr (by omega)),
    fun y hy i => (h.frame_high y hy i).of_le (Nat.cast_le.mpr (by omega))⟩

theorem point (hx : x ∈ S) : SmoothBox M E n x x := by
  have hm : ContDiffAt ℝ 3 M.g x := by
    exact_mod_cast (h.high _ hx).of_le (Nat.cast_le.mpr (show 3 ≤ n+3 by omega))
  refine ⟨⟨le_rfl,?_,?_⟩,?_,?_⟩
  all_goals
    intro y hy
    have he : y = x := le_antisymm hy.2 hy.1
    subst y
  · exact h.chart _ hx
  · exact hm
  · exact h.high _ hx
  · exact h.frame_high _ hx

theorem reserve (hx : x ∈ S) : Reserve M E n x :=
  (h.point hx).reserve (left_mem_Icc.mpr le_rfl)

theorem ratio_cont : ContinuousOn uv S :=
  (continuous_apply 0).continuousOn.div (continuous_apply 1).continuousOn
    fun y hy => (zero_lt_one.trans_le (h.chart y hy).scale).ne'

theorem weight_cont (C : Cutoff) (i : Slot) :
    ContinuousOn (fun x => C.weights (coord 0) (coord 1) x i) S :=
  (continuous_apply 1).continuousOn.mul ((C.F_continuous i).comp_continuousOn h.ratio_cont)

theorem derivative_integrable (C : Cutoff) (i : Slot) :
    IntegrableOn (fun x => C.dF (uv x) i) S volume := by
  have hh : IntegrableOn (fun x => dH (uv x)) S volume :=
    (show Integrable (fun x => singular (uv x)) (volume.restrict S) from
      singular_compact h.compact).neg.div_const 64
  have h₁ := hh.mul_continuousOn ((C.k_continuous i).comp_continuousOn h.ratio_cont) h.compact
  have h₂ := ((continuous_H.mul (C.dk_continuous i)).comp_continuousOn
    h.ratio_cont).integrableOn_compact (μ:=volume) h.compact
  exact h₁.add h₂

omit h in
theorem part_cont (h : SmoothPiece M E J.length S) (i : Slot) :
    ContinuousOn (wordPart J M E i) S :=
  fun _ hx => ((h.reserve hx).part i).continuousAt.continuousWithinAt

omit h in
theorem word_cont (h : SmoothPiece M E J.length S) (C : Cutoff) :
    ContinuousOn (wordCurrent J C M E) S := by
  have ht (i : Slot) := (h.weight_cont C i).smul (h.part_cont i)
  unfold wordCurrent weighted
  simp only [Fin.sum_univ_four]
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)

omit h in
theorem part_integrable (h : SmoothPiece M E J.length S) (C : Cutoff) (i : Slot) :
    IntegrableOn (wordPartDiv J M E C i) S volume := by
  have he (j : Slot) : ContinuousOn (fun y => wordPart J M E i y j) S :=
    (continuous_apply j).comp_continuousOn (h.part_cont i)
  have hd : ContinuousOn (M.divergence (wordPart J M E i)) S :=
    fun _ hx => (Lorentz.div_cont (h.domain hx) ((h.reserve hx).part i)).continuousWithinAt
  have h₁ := (h.weight_cont C i).mul hd
  have h₂ := (he 1).mul ((C.F_continuous i).comp_continuousOn h.ratio_cont)
  have h₃ := (he 0).sub ((he 1).mul h.ratio_cont)
  exact ((h₁.add h₂).integrableOn_compact h.compact).add
    ((h.derivative_integrable C i).mul_continuousOn h₃ h.compact)

omit h in
theorem word_integrable (h : SmoothPiece M E J.length S) (C : Cutoff) :
    IntegrableOn (M.divergence (wordCurrent J C M E)) S volume := by
  have hi := integrable_finsetSum (μ:=volume.restrict S) Finset.univ
    (f:=wordPartDiv J M E C) (fun i _ => h.part_integrable C i)
  apply hi.congr
  filter_upwards [ae_restrict_mem h.compact.measurableSet,
    ae_restrict_of_ae (Wedge.away 0 0)] with x hx hu
  exact ((h.point hx).word_split C (left_mem_Icc.mpr le_rfl) hu).symm

theorem hierarchy_cont (C : Cutoff) : ContinuousOn (hierarchy n C M E) S := by
  intro x hx
  unfold ContinuousWithinAt hierarchy
  exact tendsto_finsetSum (through n) fun _ hi => (h.restrict (modes_le hi)).word_cont C x hx

theorem hierarchy_diff (C : Cutoff) (hx : x ∈ S) (hn : x 0 ≠ 0) :
    DifferentiableAt ℝ (hierarchy n C M E) x :=
  (h.point hx).hierarchy_diff C (left_mem_Icc.mpr le_rfl) hn

theorem flat_integrable (C : Cutoff) :
    IntegrableOn (M.divergence (hierarchy n C M E)) S volume := by
  have hi := integrable_finsetSum (μ:=volume.restrict S) (through n)
    (f:=fun I => M.divergence (wordCurrent (modes I) C M E))
    (fun I hi => (h.restrict (modes_le hi)).word_integrable C)
  apply hi.congr
  filter_upwards [ae_restrict_mem h.compact.measurableSet,
    ae_restrict_of_ae (Wedge.away 0 0)] with x hx hu
  exact (M.div_sum (X:=fun I => wordCurrent (modes I) C M E)
    (fun _ hi => ((h.point hx).weaken (modes_le hi)).word_diff C
      (left_mem_Icc.mpr le_rfl) hu)).symm

theorem hierarchy_integrable (C : Cutoff) :
    Integrable (M.divergence (hierarchy n C M E)) (M.volumeOn S) := by
  rw [M.physical_integrable h.compact.measurableSet h.domain]
  exact (h.flat_integrable C).continuousOn_mul (M.volumeContinuous h.domain) h.compact

end SmoothPiece
end Vacuum.Geometry.Spin.Spherical.Calc
