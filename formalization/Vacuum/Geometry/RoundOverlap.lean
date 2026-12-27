module

public import Vacuum.Geometry.RoundAtlasFlow
import Mathlib.Tactic.Ring

/-!
Compatibility of all spin Lie words in the stereographic atlas.
The qualitative pole hypothesis is obtained here from ordinary
finite differentiability on the two charts, without a prescribed
rate or constant in the unbounded chart.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set Complex Filter
open scoped Topology

def overlap (m : ℕ) (f g : Section) := ∀ z ∈ punctured, g (invert z) = unit z ^ m * f z

variable {f g : Section} {m n : ℕ} {z : Point}

theorem lie_flow (b : Direction) (m : ℝ) (f : Section) (z : Point) :
    lie b m f z = D (flow b z) f z + m * I * phase b z * f z := by
  have he : flow b z = X b z • dir 0 + Y b z • dir 1 := by
    funext i
    fin_cases i <;> simp [flow,dir]
  simp only [lie,D,he,map_add,map_smul,real_smul]

theorem unit_pow_flow (b : Direction) (h : z ∈ punctured) (k : ℕ) :
    D (flow b z) (fun y => unit y ^ k) z =
      k * I * (phase b z - (phase (opposite b) (invert z) : ℂ)) * unit z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [product (f:=fun y => unit y ^ k) ((unit_diff h).pow _) (unit_diff h),ih,unit_flow _ h]
    push_cast
    ring

theorem overlap.lie (h : overlap m f g) (b : Direction)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    overlap m (Round.lie b m f) (Round.lie (opposite b) m g) := by
  intro z hz
  have he : g ∘ invert =ᶠ[𝓝 z] fun y => unit y ^ m * f y :=
    (punctured_open.eventually_mem hz).mono fun _ hy => h _ hy
  have hd := D_congr he (flow b z)
  rw [D_comp _ (hg _) ((invert_reg hz 1).differentiableAt one_ne_zero),
    product (f:=fun y => unit y ^ m) ((unit_diff hz).pow _) (hf _),invert_flow _ hz,unit_pow_flow _ hz] at hd
  rw [lie_flow,lie_flow,hd,h z hz]
  push_cast
  ring

theorem overlap.words (h : overlap m f g) (hf : ∀ z, ContDiffAt ℝ n f z)
    (hg : ∀ z, ContDiffAt ℝ n g z) {J : List Direction} (hj : J.length ≤ n) :
    overlap m (lift J m f) (lift (J.map opposite) m g) := by
  induction J with
  | nil => exact h
  | cons b J ih =>
    simp only [List.length_cons] at hj
    refine (ih (by omega)).lie b ?_ ?_
    · intro z
      exact (lift_regular J _ (k:=1) (hf z) (by omega)).differentiableAt (by simp)
    · intro z
      exact (lift_regular (J.map opposite) _ (k:=1) (hg z)
        (by rw [List.length_map]; omega)).differentiableAt (by simp)

theorem overlap.bounded (h : overlap m f g) (hf : Continuous f) (hg : Continuous g) :
    ∃ B, ∀ z, ‖f z‖ ≤ B := by
  have hc : IsCompact disk := isCompact_Icc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max A B,fun z => ?_⟩
  rcases cover z with hz|⟨hp,hz⟩
  · exact (hA z hz).trans (le_max_left _ _)
  · have ht := hB (invert z) hz
    rw [h z hp,norm_mul,norm_pow,norm_unit hp,one_pow,one_mul] at ht
    exact ht.trans (le_max_right _ _)

theorem overlap.pole (h : overlap m f g) (hf : ∀ z, ContDiffAt ℝ n f z)
    (hg : ∀ z, ContDiffAt ℝ n g z) :
    Round.pole n m f := by
  intro J hj
  apply (h.words hf hg hj).bounded
  · exact continuous_iff_continuousAt.mpr fun z =>
      (lift_regular J _ (k:=0) (hf z) (by omega)).continuousAt
  · exact continuous_iff_continuousAt.mpr fun z =>
      (lift_regular (J.map opposite) _ (k:=0) (hg z)
        (by rw [List.length_map]; omega)).continuousAt

end Vacuum.Geometry.Spin.Spherical.Round
