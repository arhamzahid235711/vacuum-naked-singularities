module

public import Vacuum.Splice.Stitch

/-!
# Exact optical compactification on a positive affine interval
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

def linear (α β t : ℝ) := α + (β-α)*t

def place (α β t : ℝ) := compact (linear α β t)

def localize (α β : ℝ) (z : ℝ × X) := (rescale α β (affine z.1),z.2)

def expand (α β : ℝ) (z : ℝ × X) := (place α β z.1,z.2)

def middle (K : Set X) (α β : ℝ) := Icc (compact α) (compact β) ×ˢ K

def ends (K : Set X) (α β : ℝ) :=
  (Icc (0:ℝ) (compact α) ∪ Icc (compact β) 1) ×ˢ K

theorem linear_mem (h : α < β) (ht : t ∈ Icc (0:ℝ) 1) : linear α β t ∈ Icc α β := by
  have hp := sub_pos.mpr h
  unfold linear
  constructor <;> nlinarith [ht.1,ht.2]

theorem time_lip (hs : 0 < s) (ht : 0 < t) : dist (compact s) (compact t) ≤ dist s t := by
  have he : compact s - compact t = (s-t)/((1+s)*(1+t)) := by
    unfold compact
    field_simp
    ring
  rw [Real.dist_eq,Real.dist_eq,he,abs_div,abs_of_pos (show 0 < (1+s)*(1+t) by positivity)]
  exact div_le_self (abs_nonneg _) (by nlinarith)

theorem inverse_time (hα : 0 < α) (h : α < β) (ht : t ∈ Icc (compact α) (compact β)) :
    t ∈ Ioo (0:ℝ) 1 ∧ affine t ∈ Icc α β := by
  have hu := (compact_mem hα).1.trans_le ht.1
  have hv := ht.2.trans_lt (compact_mem (hα.trans h)).2
  refine ⟨⟨hu,hv⟩,?_⟩
  have hi := (div_le_iff₀ (show 0 < 1+α by positivity)).mp ht.1
  have hb := hα.trans h
  have hj := (le_div_iff₀ (show 0 < 1+β by positivity)).mp ht.2
  rw [affine,mem_Icc,le_div_iff₀ (sub_pos.mpr hv),div_le_iff₀ (sub_pos.mpr hv)]
  constructor <;> linarith


theorem linear_rescale (h : α < β) (s : ℝ) : linear α β (rescale α β s) = s := by
  unfold linear rescale
  have hh := sub_pos.mpr h
  field_simp
  ring

theorem rescale_linear (h : α < β) (s : ℝ) : rescale α β (linear α β s) = s := by
  unfold linear rescale
  have hh := sub_pos.mpr h
  field_simp
  ring

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem cylinder_cover (α β : ℝ) : cylinder K ⊆ middle K α β ∪ ends K α β := by
  intro z hz
  rcases le_total z.1 (compact α) with hh | hh
  · exact Or.inr ⟨Or.inl ⟨hz.1.1,hh⟩,hz.2⟩
  rcases le_total z.1 (compact β) with hk | hk
  · exact Or.inl ⟨⟨hh,hk⟩,hz.2⟩
  exact Or.inr ⟨Or.inr ⟨hk,hz.1.2⟩,hz.2⟩

theorem place_lipschitz (hα : 0 < α) (h : α < β)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (place α β s) (place α β t) ≤ max 1 (β-α) * dist s t := by
  refine (time_lip (hα.trans_le (linear_mem h hs).1)
    (hα.trans_le (linear_mem h ht).1)).trans ?_
  rw [Real.dist_eq,Real.dist_eq,linear,linear,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem expand_local (h : α < β) (hz : z.1 ∈ Ioo (0:ℝ) 1) :
    expand α β (localize α β z) = z := by
  simp only [expand,localize,place,linear_rescale h,compact_affine hz]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem local_expand (h : α < β) (hz : 0 < linear α β z.1) :
    localize α β (expand α β z) = z := by
  simp only [expand,localize,place,affine_compact hz,rescale_linear h]

end Vacuum.Splice
