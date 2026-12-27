module

public import Vacuum.Splice.Window

/-!
# Transformation of the singular power on the middle band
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

theorem Window.weight (h : Window K S L P ψ) (hz : z ∈ S)
    (hc : InRange K c) (hne : z.1 ≠ ψ (c z.2)) (hs : σ ≤ 1) :
    dist (P z).1 (c (P z).2) ^ (σ-1) ≤ L^(1-σ) * dist z.1 (ψ (c z.2)) ^ (σ-1) := by
  have hL := one_pos.trans_le h.large
  have hw := Real.rpow_le_rpow_of_nonpos (div_pos (dist_pos.mpr hne) hL)
    ((div_le_iff₀' hL).mpr (h.separate hz hc)) (sub_nonpos.mpr hs)
  rwa [Real.div_rpow dist_nonneg hL.le,div_eq_inv_mul,← Real.rpow_neg hL.le,
    neg_sub] at hw

theorem Window.ne (h : Window K S L P ψ) (hz : z ∈ S)
    (hne : z.1 ≠ ψ (c z.2)) : (P z).1 ≠ c (P z).2 := by
  intro he
  apply hne
  exact (h.recovers z hz).symm.trans (congrArg ψ (he.trans (congrArg c (h.labels z hz))))

theorem Window.bounds (h : Window K S L P ψ) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ (∀ z ∈ S, ‖fderiv ℝ P z‖ ≤ M) ∧
      (∀ z ∈ S, ‖hessian P z‖ ≤ N) := by
  have hh : ContinuousOn (fderiv ℝ P) S :=
    fun _ hz => ((h.reg _ hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hi : ContinuousOn (hessian P) S := fun _ hz =>
    (((h.reg _ hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn hh
  obtain ⟨N,hN⟩ := h.compact.exists_bound_of_continuousOn (E := Hess X (ℝ × X)) hi
  exact ⟨|M|,|N|,abs_nonneg _,abs_nonneg _,fun _ hz => (hM _ hz).trans (le_abs_self _),
    fun _ hz => (hN _ hz).trans (le_abs_self _)⟩

def Cost (S : Set (ℝ × X)) (A σ : ℝ) (c : X → ℝ) (f : ℝ × X → E) :=
  ∀ z ∈ S, z.1 ≠ c z.2 → DifferentiableAt ℝ (fderiv ℝ f) z ∧
    ‖hessian f z‖ ≤ A * dist z.1 (c z.2)^(σ-1)


theorem Window.cost (h : Window K S L P ψ) (hc : InRange K c)
    (hg : Agrees S P f g) (hp : PowerBound K A B σ c (fderiv ℝ g))
    {M N : ℝ} (hr : 0 ≤ R) (hn : 0 ≤ N)
    (hg' : ∀ z ∈ cylinder K, ‖fderiv ℝ g z‖ ≤ R)
    (hi : ∀ z ∈ S, ‖fderiv ℝ P z‖ ≤ M) (hj : ∀ z ∈ S, ‖hessian P z‖ ≤ N) :
    Cost S (R*N + A*L^(1-σ)*M^2) σ (ψ ∘ c) f := by
  intro z hz he
  have hL := one_pos.trans_le h.large
  have hA := hp.nonneg
  have hm := h.maps hz
  have ht := h.ne (c := c) hz he
  have hd := h.twice hz hg (hp.classical _ hm ht)
  refine ⟨hd.differentiableAt,?_⟩
  have hz₀ : z.1 ∈ Icc (0:ℝ) 1 := (h.recovers _ hz) ▸ h.range hm.1
  have hz₁ : ψ (c z.2) ∈ Icc (0:ℝ) 1 := h.range (hc _ ((h.labels _ hz) ▸ hm.2))
  have hu : dist z.1 (ψ (c z.2)) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz₀.1,hz₀.2,hz₁.1,hz₁.2]
  have hw := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (dist_pos.mpr he) hu (sub_nonpos.mpr hp.subunit)
  have ha := (hp.bound _ hm ht).trans (mul_le_mul_of_nonneg_left
    (h.weight hz hc he hp.subunit) hA)
  rw [hessian,hd.fderiv,add_mul]
  apply (chain_norm _).trans
  refine add_le_add ?_ ?_
  · exact (mul_le_mul (hg' _ hm) (hj _ hz) (norm_nonneg (hessian P z)) hr).trans
      (le_mul_of_one_le_right (mul_nonneg hr hn) hw)
  · have hb := pow_le_pow_left₀ (norm_nonneg _) (hi _ hz) 2
    simp only [Function.comp_apply]
    exact (mul_le_mul ha hb (sq_nonneg _) (by positivity)).trans_eq (by ring)

end Vacuum.Splice
