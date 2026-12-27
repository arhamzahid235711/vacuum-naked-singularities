module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The compactified affine distance

The affine coordinate is positive in the interior. All identities of
measures below are on open intervals, so neither endpoint contributes.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory

namespace Vacuum.Optical

def compact (s : ℝ) := s / (1+s)
def affine (u : ℝ) := u / (1-u)
def jac (u : ℝ) := ((1-u)^2)⁻¹

variable {s u : ℝ}

theorem compact_mem (h : 0 < s) : compact s ∈ Ioo (0:ℝ) 1 := by
  rw [compact]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem affine_pos (h : u ∈ Ioo (0:ℝ) 1) : 0 < affine u :=
  div_pos h.1 (sub_pos.mpr h.2)

theorem compact_affine (h : u ∈ Ioo (0:ℝ) 1) : compact (affine u) = u := by
  have hh := affine_pos h
  rw [compact,div_eq_iff (by positivity)]
  rw [affine]
  have h' := sub_pos.mpr h.2
  field_simp
  ring

theorem affine_compact (h : 0 < s) : affine (compact s) = s := by
  have hh := sub_pos.mpr (compact_mem h).2
  rw [affine,div_eq_iff hh.ne',compact]
  field_simp
  ring

theorem compact_deriv (h : 0 < s) :
    HasDerivAt compact ((1-compact s)^2) s := by
  have hid := hasDerivAt_id' s
  convert hid.div (hid.const_add 1) (by positivity) using 1
  · rfl
  rw [compact]
  field_simp
  ring

theorem affine_deriv (h : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt affine (jac u) u := by
  have hid := hasDerivAt_id' u
  have h' := sub_pos.mpr h.2
  convert hid.div (hid.const_sub 1) h'.ne' using 1
  · rfl
  rw [jac]
  field_simp
  ring

theorem image_affine : affine '' Ioo (0:ℝ) 1 = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact affine_pos hu
  exact fun h => ⟨compact s,compact_mem h,affine_compact h⟩

theorem affine_inj : InjOn affine (Ioo (0:ℝ) 1) :=
  fun u hu v hv he => by rw [← compact_affine hu,he,compact_affine hv]

theorem pull_integral (f : ℝ → ℝ) :
    (∫ s in Ioi 0, f s) = ∫ u in Ioo 0 1, jac u * f (affine u) := by
  rw [← image_affine, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ h => (affine_deriv h).hasDerivWithinAt) affine_inj]
  have hj (u : ℝ) : |jac u| = jac u := abs_of_nonneg (by unfold jac; positivity)
  simp only [hj,smul_eq_mul]

theorem pull_integrable (f : ℝ → ℝ) :
    IntegrableOn f (Ioi 0) ↔ IntegrableOn (fun u => jac u * f (affine u)) (Ioo 0 1) := by
  rw [← image_affine, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ h => (affine_deriv h).hasDerivWithinAt) affine_inj]
  have hj (u : ℝ) : |jac u| = jac u := abs_of_nonneg (by unfold jac; positivity)
  simp only [hj,smul_eq_mul]

theorem pull {f g : ℝ → ℝ}
    (eq : (fun u => jac u * f (affine u)) =ᵐ[volume.restrict (Ioo 0 1)] g)
    (hg : IntegrableOn g (Ioo 0 1)) :
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi 0, f s) = ∫ u in Ioo 0 1, g u := by
  rw [pull_integral,pull_integrable]
  exact ⟨hg.congr eq.symm,integral_congr_ae eq⟩

theorem tendsto_compact : Tendsto compact atTop (𝓝 1) := by
  have ht := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:ℝ)
    tendsto_id)).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,compact]
  field_simp
  ring

end Vacuum.Optical
