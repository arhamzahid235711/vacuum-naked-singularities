module

public import Vacuum.Splice.Budget

/-!
# Convergence on the middle band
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

theorem stationary {V W : Type*} [UniformSpace W] {U : Set V} (k : V → W) :
    TendstoUniformlyOn (fun _ => k) k l U :=
  fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu

theorem Window.cont (h : Window K S L P ψ) : ContinuousOn P S := fun _ hz =>
  (h.reg _ hz).continuousAt.continuousWithinAt

theorem Window.grad (h : Window K S L P ψ) : ContinuousOn (fderiv ℝ P) S := fun _ hz =>
  ((h.reg _ hz).continuousAt_fderiv (by simp)).continuousWithinAt

theorem Window.second (h : Window K S L P ψ) : ContinuousOn (hessian P) S := fun _ hz =>
  (((h.reg _ hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
    (by simp)).continuousWithinAt

variable {D : ℝ} (h : Window K S L P ψ)
  (q : TwoJets l K A B σ d c G g)
  (he : Agrees S P f g) (hE : ∀ᶠ i in l, Agrees S P (F i) (G i))
include h q he hE

theorem Window.values : TendstoUniformlyOn F f l S := by
  obtain ⟨_,hv⟩ := q.values_limit
  have hu := (hv.uniform.comp P).mono h.maps
  exact (hu.congr_right (fun _ hz => (he _ hz).eq_of_nhds.symm)).congr
    (hE.mono fun _ hi _ hz => (hi _ hz).eq_of_nhds.symm)

theorem Window.gradient : TendstoUniformlyOn (fun i => fderiv ℝ (F i)) (fderiv ℝ f) l S := by
  have hh := Geometry.compact_composition h.compact
    (uniform_pair ((q.gradient.uniform.comp P).mono h.maps) (stationary (fderiv ℝ P)))
    ((q.gradient.ref.cont.comp h.cont h.maps).prodMk h.grad) (fun p => p.1.comp p.2)
    (fun _ _ => (continuous_fst.clm_comp continuous_snd).continuousAt)
  exact (hh.congr_right (fun _ hz => (h.germ hz he).eq_of_nhds.symm)).congr
    (hE.mono fun _ hi _ hz => (h.germ hz hi).eq_of_nhds.symm)


theorem Window.hessians [FiniteDimensional ℝ X] [NeBot l] {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn (fun i => hessian (F i)) (hessian f) l
      {z ∈ S | r ≤ dist z.1 (ψ (c z.2))} := by
  let U := {z ∈ S | r ≤ dist z.1 (ψ (c z.2))}
  have hs : U ⊆ S := fun _ hz => hz.1
  have hb := q.gradient.ref.lip
  have hL := one_pos.trans_le h.large
  have hc : LipschitzOnWith ⟨L*B,by positivity⟩ (ψ ∘ c) K :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (h.bound _ (q.cut _ hx) _ (q.cut _ hy)).trans (by
        change _ ≤ L*B * dist x y
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (q.gradient.ref.graph _ hx _ hy) hL.le)
  have hm : MapsTo Prod.snd S K := fun _ hz => h.labels _ hz ▸ (h.maps hz).2
  have hδ : ContinuousOn (fun z : ℝ × X => dist z.1 (ψ (c z.2))) S :=
    continuous_dist.comp_continuousOn (continuousOn_fst.prodMk
      (hc.continuousOn.comp continuousOn_snd hm))
  have hu : IsCompact U := h.compact.of_isClosed_subset
    (hδ.preimage_isClosed_of_isClosed h.compact.isClosed isClosed_Ici) hs
  have hv := ((q.gradient.uniform.comp P).mono h.maps).mono hs
  have he' := q.gradient.derivative _ (div_pos hr hL)
  have hd := (he'.comp P).mono (h.away q.cut r)
  have ha := he'.continuousOn (by
    apply Eventually.frequently
    filter_upwards [q.gradient.regular] with i hi
    exact hi.mono fun _ hz => hz.1)
  have ht := Geometry.compact_composition (Y := Oper (ℝ × X) E × Oper (ℝ × X) (ℝ × X))
    (Z := Hess X E) hu (uniform_pair (uniform_pair (V := Hess X E) hv hd)
      (stationary (jetPair P)))
    ((((q.gradient.ref.cont.comp h.cont h.maps).mono hs).prodMk
      (ha.comp (h.cont.mono hs) (h.away q.cut r))).prodMk ((h.grad.prodMk h.second).mono hs))
    chain (fun _ _ => chain_cont.continuousAt)
  apply (ht.congr_right (g := hessian f) ?_).congr
  · filter_upwards [hE,q.gradient.smooth] with i hi hg z hz
    exact (h.twice hz.1 hi ((hg _ (h.maps hz.1)).differentiableAt (by simp))).fderiv.symm
  · intro z hz
    have hn := dist_pos.mp (hr.trans_le hz.2)
    exact (h.twice hz.1 he (q.gradient.ref.classical _ (h.maps hz.1) (h.ne hz.1 hn))).fderiv.symm

end Vacuum.Splice
