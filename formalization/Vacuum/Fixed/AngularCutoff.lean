module

public import Vacuum.Fixed.CutoffExample
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform angular derivatives of the polar cutoff

For every order j a single constant bounds γʲ times the ordinary
polar-angle derivative for all 0 < γ ≤ π/4. Reflection commutes
with the change of variables up to the usual derivative sign.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace Vacuum.Fixed.Zonal

def angular (γ θ : ℝ) := exampleCutoff γ (-cos θ)

theorem transition_bound (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |iteratedDeriv j smoothTransition x| ≤ M := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc := hs.continuous_iteratedDeriv j (by simp)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 M,zero_le_one.trans (le_max_left _ _),?_⟩
  intro x
  rcases lt_or_ge x 0 with h₀ | h₀
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ => 0) :=
      eventually_of_mem (gt_mem_nhds h₀) fun _ hy => smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.iteratedDeriv_eq,iteratedDeriv_const]
    simp only [ite_self,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt x 1 with h₁ | h₁
  · rw [← Real.norm_eq_abs]
    exact (hM _ ⟨h₀,h₁⟩).trans (le_max_right _ _)
  have he : smoothTransition =ᶠ[𝓝 x] (fun _ => 1) :=
    eventually_of_mem (lt_mem_nhds h₁) fun _ hy => smoothTransition.one_of_one_le (le_of_lt hy)
  rw [he.iteratedDeriv_eq,iteratedDeriv_const]
  split
  · rw [abs_one]; exact le_max_left _ _
  rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)

theorem ramp_derivative (j : ℕ) (γ θ : ℝ) :
    iteratedDeriv j (ramp γ) θ = γ⁻¹ ^ j * iteratedDeriv j smoothTransition (θ/γ - 1) := by
  have he : ramp γ = fun u => smoothTransition (γ⁻¹ * u - 1) := by
    funext u; rw [ramp,inv_mul_eq_div]
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hl : ContDiff ℝ j (fun u => smoothTransition (u-1)) :=
    (hs.comp (f := fun u => u-1) (by fun_prop)).of_le (by simp)
  rw [he,iteratedDeriv_comp_const_mul hl,iteratedDeriv_comp_sub_const]
  simp only [inv_mul_eq_div]

theorem north_derivative {γ : ℝ} (hg : 0 < γ) (hs : 2*γ ≤ π/2) (j : ℕ) :
    EqOn (iteratedDeriv j (angular γ)) (iteratedDeriv j (ramp γ)) (Icc 0 (π/2)) := by
  have hc : ContDiff ℝ ∞ (angular γ) :=
    (example_smooth hg).comp (f := fun θ => -cos θ) (by fun_prop)
  have hn := (hc.continuous_iteratedDeriv j (by simp)).continuousOn
    (s := Icc 0 (π/2))
  have hr := ((ramp_smooth γ).continuous_iteratedDeriv j (by simp)).continuousOn
    (s := Icc 0 (π/2))
  have he : Ioo 0 (π/2) ⊆ {θ ∈ Icc 0 (π/2) |
      iteratedDeriv j (angular γ) θ = iteratedDeriv j (ramp γ) θ} := by
    intro θ ht
    have hh : angular γ =ᶠ[𝓝 θ] ramp γ :=
      eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hx => example_north hg hs hx
    exact ⟨Ioo_subset_Icc_self ht,hh.iteratedDeriv_eq j⟩
  have hh := closure_minimal he (isClosed_Icc.isClosed_eq hn hr)
  rw [closure_Ioo (by linarith [pi_pos] : (0:ℝ) ≠ π/2)] at hh
  exact fun _ hx => (hh hx).2

theorem north_to_south (j : ℕ) (γ θ : ℝ) :
    |iteratedDeriv j (angular γ) θ| = |iteratedDeriv j (angular γ) (π-θ)| := by
  have he : (fun x => angular γ (π-x)) = angular γ := by
    funext x; rw [angular,angular,cos_pi_sub,neg_neg,example_reflect]
  have hd := congrFun (iteratedDeriv_comp_const_sub j (angular γ) π) θ
  rw [he] at hd
  rw [hd,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem angular_bound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ : ℝ, 0 < γ → 2*γ ≤ π/2 →
    ∀ θ ∈ Icc 0 π, |iteratedDeriv j (angular γ) θ| ≤ M * γ⁻¹ ^ j := by
  obtain ⟨M,hM,h⟩ := transition_bound j
  refine ⟨M,hM,?_⟩
  intro γ hg hs θ ht
  have hn (t) (hh : t ∈ Icc 0 (π/2)) :
      |iteratedDeriv j (angular γ) t| ≤ M * γ⁻¹ ^ j := by
    rw [north_derivative hg hs j hh,ramp_derivative,abs_mul,abs_of_pos (by positivity : 0 < γ⁻¹ ^ j),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (h _) (by positivity)
  rcases le_or_gt θ (π/2) with hs' | hs'
  · exact hn _ ⟨ht.1,hs'⟩
  rw [north_to_south j γ θ]
  exact hn _ ⟨by linarith [ht.2],by linarith⟩

end Vacuum.Fixed.Zonal
