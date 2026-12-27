module

public import Vacuum.Splice.CompactTime

/-!
# The two coordinate inversions hold on neighborhoods of the seams
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Splice
open Band Clock

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {K : Set X} {S T : Set (ℝ × X)} {A B L R σ : ℝ}
    {c : X → ℝ} {d : ι → X → ℝ} {f g : ℝ × X → E}
    {F G : ι → ℝ × X → E} {z : ℝ × X}
    {P : ℝ × X → ℝ × X} {ψ : ℝ → ℝ}

open Optical
open Flow.Optical (rescale)
variable {α β s t : ℝ}

theorem place_window (hk : IsCompact K) (hα : 0 < α) (h : α < β) :
    Window K (middle K α β) (max 1 (β-α)) (localize α β) (place α β) := by
  have hx (z : ℝ × X) (hz : z ∈ middle K α β) := inverse_time hα h hz.1
  refine ⟨isCompact_Icc.prod hk,?_,?_,?_,fun _ _ => rfl,?_,?_,le_max_left _ _,
    fun _ hs _ ht => place_lipschitz hα h hs ht⟩
  · intro z hz
    have hh := (hx z hz).2
    exact ⟨⟨div_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub hh.2 le_rfl)⟩,hz.2⟩
  · intro z hz
    have hh := sub_pos.mpr (hx z hz).1.2
    unfold localize rescale affine
    fun_prop (disch := exact hh.ne')
  · let O := {w : ℝ × X | 0 < linear α β w.1}
    have ho : IsOpen O := isOpen_lt continuous_const (by unfold linear; fun_prop)
    refine ⟨O,ho,expand α β,?_,?_,?_⟩
    · intro z hz
      change 0 < linear α β (rescale α β (affine z.1))
      exact (linear_rescale h _).symm ▸ affine_pos (hx z hz).1
    · intro y hy
      refine ⟨?_,local_expand h hy⟩
      have hh : 0 < 1 + (α + (β-α)*y.1) :=
        add_pos one_pos (show 0 < linear α β y.1 from hy)
      unfold expand place compact linear
      fun_prop (disch := exact hh.ne')
    · intro z hz
      filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem (hx z hz).1)]
        with w hw
      exact expand_local h hw
  · exact fun _ hz => congrArg Prod.fst (expand_local h (hx _ hz).1)
  · exact fun _ hs => Ioo_subset_Icc_self
      (compact_mem (hα.trans_le (linear_mem h hs).1))

end Vacuum.Splice
