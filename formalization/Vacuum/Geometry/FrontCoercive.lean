module

public import Vacuum.Geometry.FullBox
public import Vacuum.Geometry.RecoveryInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Physical normal trace coercivity (G9). The unweighted tangential
coordinate square sums through arbitrary order are estimated by the
outgoing flux trace of the very same hierarchy as the bulk estimate.
The constant is uniform in all regularizations of the signed chart.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell MeasureTheory

abbrev Three := Fin 3 → ℝ

def plane (y : Three) : Vec := (0 : Fin 4).insertNth (α := fun _ => ℝ) 0 y

def faceBox (a b : Vec) := Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove)

def faceOrder (n : ℕ) (M : Lorentz) (E : Tetrad) (a b : Vec) :=
  ∫ y in faceBox a b, frontSum n M E (plane y)

variable {n : ℕ} {M : Lorentz} {E : Tetrad} {x a b : Vec} {K : Set Vec}
    {D ε B : ℝ}

theorem plane_zero (y : Three) : plane y 0 = 0 := by simp [plane]

theorem plane_cont : Continuous plane :=
  Continuous.finInsertNth (A:=fun _ => ℝ) 0 continuous_const continuous_id

theorem plane_maps (h : (0:ℝ) ∈ Icc (a 0) (b 0)) :
    MapsTo plane (faceBox a b) (Icc a b) := fun _ hy => Fin.insertNth_mem_Icc.mpr ⟨h,hy⟩

theorem Reserve.frontSum_cont (h : Reserve M E n x) :
    ContinuousAt (frontSum n M E) x := by
  have hw := h.W_reg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  exact (sumSq_cont (contDiffAt_pi.mp hw 3)).add (sumSq_cont (contDiffAt_pi.mp hw 4))

theorem front_density (h : NormalizedAt M E x) (hu : FrontAt M E x)
    (hb : AngularBound E x B) (n : ℕ) (C : Cutoff) :
    uHierarchy n M E x ≤ B^2 * M.densitize (hierarchy n C M E) x 0 := by
  have hh := h.density_lower hb
  have hs := h.scale
  have he : 1 ≤ B ^ 2 * M.volumeDensity x * x 1 :=
    one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hs).trans hh) hs
  have hn : 0 ≤ uHierarchy n M E x :=
    Finset.sum_nonneg fun _ _ => uDensity_nonneg ..
  apply (le_mul_of_one_le_left hn he).trans_eq
  simp only [Lorentz.densitize,Pi.smul_apply,smul_eq_mul,hierarchical_u hu,mul_assoc]

theorem front_coercive (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {a b : Vec} {D ε : ℝ},
      SmoothBox M E n a b → (∀ i, a i < b i) → (0:ℝ) ∈ Icc (a 0) (b 0) →
      ShellNorms n M E (M.volumeOn (Icc a b)) K D ε →
      (∀ y ∈ faceBox a b, FrontAt M E (plane y)) → ∀ C : Cutoff,
      faceOrder n M E a b ≤ A * M.faceFlux (hierarchy n C M E) a b 0 0 := by
  obtain ⟨B,hB,hb⟩ := cutoff_bound hc hk
  obtain ⟨A,hA,ha⟩ := front_inverse n hc hk
  refine ⟨A*B^2,by positivity,?_⟩
  intro M E a b D ε s ht hu h ht' C
  obtain ⟨he,hg⟩ := s.global_charts ht hc h hB hb
  have hf : ContinuousOn (frontSum n M E) (Icc a b) :=
    fun _ hx => (s.reserve hx).frontSum_cont.continuousWithinAt
  have hf' := hf.comp plane_cont.continuousOn (plane_maps hu)
  have hp : ContinuousOn (fun y => M.densitize (hierarchy n C M E) (plane y) 0)
      (faceBox a b) := by
    have hp' : ContinuousOn (M.densitize (hierarchy n C M E)) (Icc a b) :=
      (M.volumeContinuous s.domain).smul (s.hierarchy_cont C)
    exact (continuous_apply 0).comp_continuousOn
      (hp'.comp plane_cont.continuousOn (plane_maps hu))
  unfold faceOrder Lorentz.faceFlux
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hf'.integrableOn_compact isCompact_Icc)
    ((hp.const_mul _).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro y hy
  have hm := plane_maps hu hy
  have hr := ha (he hm) (s.reserve hm) (plane_zero y)
  rw [mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_left
    (front_density (s.chart _ hm) (ht' y hy) (hg _ hm) n C) hA)

end Vacuum.Geometry.Spin.Spherical.Calc
