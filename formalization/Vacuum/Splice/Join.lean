module

public import Vacuum.Splice.Passage

/-!
# Two closed pieces with their common ambient profile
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

theorem join_limits {Y V : Type*} [UniformSpace V] {S T U : Set Y}
    {Q : ι → Y → V} {p : Y → V}
    (hs : TendstoUniformlyOn Q p l S) (ht : TendstoUniformlyOn Q p l T) (hu : U ⊆ S ∪ T) :
    TendstoUniformlyOn Q p l U := by
  intro u h
  filter_upwards [hs u h,ht u h] with i hi hj x hx
  exact (hu hx).elim (hi x) (hj x)

theorem Window.joined (h : Window K S L P ψ) (hc : InRange K c)
    (hg : Agrees S P f g) (hp : PowerBound K A B σ c (fderiv ℝ g))
    {M N D : ℝ} (hr : 0 ≤ R) (hn : 0 ≤ N)
    (hg' : ∀ z ∈ cylinder K, ‖fderiv ℝ g z‖ ≤ R)
    (hi : ∀ z ∈ S, ‖fderiv ℝ P z‖ ≤ M) (hj : ∀ z ∈ S, ‖hessian P z‖ ≤ N)
    (ht : IsCompact T) (hu : cylinder K ⊆ S ∪ T)
    (hd : ContinuousOn (fderiv ℝ f) T)
    (he : ∀ z ∈ T, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hD : 0 ≤ D) (hT : ∀ z ∈ T, ‖hessian f z‖ ≤ D) :
    PowerBound K (max (R*N + A*L^(1-σ)*M^2) D) (L*B) σ (ψ ∘ c) (fderiv ℝ f) := by
  have hb := hp.lip
  have hL := one_pos.trans_le h.large
  have hq := h.cost hc hg hp hr hn hg' hi hj
  refine ⟨hp.convex,hD.trans (le_max_right _ _),by positivity,hp.pos,hp.subunit,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [mul_assoc]
    exact (h.bound _ (hc x hx) _ (hc y hy)).trans
      (mul_le_mul_of_nonneg_left (hp.graph x hx y hy) hL.le)
  · have hs : ContinuousOn (fderiv ℝ f) S :=
      ((hp.cont.comp h.cont h.maps).clm_comp h.grad).congr fun _ hz =>
        (h.germ hz hg).eq_of_nhds
    exact (hs.union_of_isClosed hd h.compact.isClosed ht.isClosed).mono hu
  · intro z hz hne
    exact (hu hz).elim (fun hw => (hq z hw hne).1) (he z)
  · intro z hz hne
    have hw := Real.rpow_nonneg (dist_nonneg (x := z.1) (y := (ψ ∘ c) z.2)) (σ-1)
    rcases hu hz with hw'|hw'
    · exact (hq z hw' hne).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
    have hd : dist z.1 (ψ (c z.2)) ≤ 1 := by
      rw [Real.dist_eq,abs_le]
      obtain ⟨hl,hr⟩ := h.range (hc z.2 hz.2)
      constructor <;> linarith [hz.1.1,hz.1.2]
    exact ((hT z hw').trans (le_mul_of_one_le_right hD
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.mpr hne) hd
        (sub_nonpos.mpr hp.subunit)))).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

end Vacuum.Splice
