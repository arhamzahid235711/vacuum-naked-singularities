module

public import Vacuum.Clock.Range
public import Vacuum.Band.Corrected

/-!
# Uniform control of the moving evaluation points

The positive lower bound converts the value error of the forward
clock into an inverse error. Differentiation of the inverse itself
uses only the regular branch and the triangular formula.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Clock
open Band

variable {ι : Type*} {l : Filter ι}

theorem compose {B V W : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]
    {S : Set B} {K : Set V} {u : B → V} {U : ι → B → V} {g : V → W} {G : ι → V → W}
    (hk : IsCompact K) (hc : ContinuousOn g K) (hg : TendstoUniformlyOn G g l K)
    (hu : TendstoUniformlyOn U u l S) (hm : MapsTo u S K)
    (hi : ∀ᶠ i in l, MapsTo (U i) S K) :
    TendstoUniformlyOn (fun i => G i ∘ U i) (g ∘ u) l S := by
  apply tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) _ (half_pos he)
  filter_upwards [hi,tendstoUniformlyOn_iff.mp hu δ hd,tendstoUniformlyOn_iff.mp hg _
    (half_pos he)] with i hi' hu' hg' z hz
  have ha := hδ _ (hm hz) _ (hi' hz) (hu' z hz)
  exact (dist_triangle _ (g (U i z)) _).trans_lt
    ((add_lt_add ha (hg' _ (hi' hz))).trans_eq (add_halves ε))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A common band for all sufficiently small repairs. -/
structure Stable (l : Filter ι) (K : Set X) (m M : ℝ)
    (H : ι → ℝ × X → ℝ) (h : ℝ × X → ℝ) : Prop where
  compact : IsCompact K
  ref : Valid K m M h
  app : ∀ᶠ i in l, Valid K m M (H i)
  value : TendstoUniformlyOn H h l (cylinder K)
  first : TendstoUniformlyOn (fun i => fderiv ℝ (H i)) (fderiv ℝ h) l (cylinder K)
  higher : TendstoUniformlyOn (fun i => hessian (H i)) (hessian h) l (cylinder K)

variable {K : Set X} {m M : ℝ} {h : ℝ × X → ℝ} {H : ι → ℝ × X → ℝ}

namespace Stable

theorem inverse (s : Stable l K m M H h) :
    TendstoUniformlyOn (fun i => undo (H i)) (undo h) l (cylinder K) := by
  apply tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [s.app,tendstoUniformlyOn_iff.mp s.value _
    (mul_pos s.ref.pos he)] with i hi hu z hz
  have ht := s.ref.lower (s.ref.maps hz) (hi.maps hz)
    ((s.ref.snd hz).trans (hi.snd hz).symm)
  have hb := hu _ (hi.maps hz)
  rw [s.ref.fst hz,dist_comm z.1] at ht
  rw [hi.fst hz] at hb
  exact lt_of_mul_lt_mul_left (ht.trans_lt hb) s.ref.pos.le

variable [CompleteSpace X]

theorem continuous (s : Stable l K m M H h) : ContinuousOn (undo h) (cylinder K) :=
  fun _ hz => (s.ref.inverse_reg hz).continuousAt.continuousWithinAt

omit [CompleteSpace X] in
theorem eval_first (s : Stable l K m M H h) :
    TendstoUniformlyOn (fun i => fderiv ℝ (H i) ∘ undo (H i))
      (fderiv ℝ h ∘ undo h) l (cylinder K) :=
  compose (isCompact_Icc.prod s.compact)
    (fun _ hz => ((s.ref.regular _ hz).continuousAt_fderiv (by simp)).continuousWithinAt)
    s.first s.inverse s.ref.maps (s.app.mono fun _ hi => hi.maps)

omit [CompleteSpace X] in
theorem eval_second (s : Stable l K m M H h) :
    TendstoUniformlyOn (fun i => hessian (H i) ∘ undo (H i))
      (hessian h ∘ undo h) l (cylinder K) :=
  compose (isCompact_Icc.prod s.compact)
    (fun _ hz => (((s.ref.regular _ hz).fderiv_right (m := 1)
      (by norm_num)).continuousAt_fderiv (by simp)).continuousWithinAt)
    s.higher s.inverse s.ref.maps (s.app.mono fun _ hi => hi.maps)


theorem continuous_first (s : Stable l K m M H h) :
    ContinuousOn (fderiv ℝ h ∘ undo h) (cylinder K) :=
  (show ContinuousOn (fderiv ℝ h) (cylinder K) from
    fun _ hz => ((s.ref.regular _ hz).continuousAt_fderiv
      (by simp)).continuousWithinAt).comp s.continuous s.ref.maps

theorem continuous_second (s : Stable l K m M H h) :
    ContinuousOn (hessian h ∘ undo h) (cylinder K) :=
  (show ContinuousOn (hessian h) (cylinder K) from
    fun _ hz => (((s.ref.regular _ hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by simp)).continuousWithinAt).comp s.continuous s.ref.maps

theorem first_inverse (s : Stable l K m M H h) :
    TendstoUniformlyOn (fun i => fderiv ℝ (undo (H i))) (fderiv ℝ (undo h)) l (cylinder K) := by
  have he := Geometry.compact_composition (isCompact_Icc.prod s.compact)
    s.eval_first s.continuous_first backward
      (fun z hz => (backward_smooth (s.ref.positive (s.ref.maps hz)).2).continuousAt)
  exact (he.congr_right (fun _ hz => (s.ref.inverse_jet hz).1.symm)).congr
    (s.app.mono fun _ hi _ hz => (hi.inverse_jet hz).1.symm)

omit [CompleteSpace X] in
theorem second_cont {p : Row X × Hess X ℝ} (hp : 0 < p.1 (1,0)) :
    ContinuousAt (fun q : Row X × Hess X ℝ => second q.1 q.2) p := by
  have hb := backward_smooth hp
  have fst : ContinuousAt (@Prod.fst (Row X) (Hess X ℝ)) p := continuousAt_fst
  have hd := (hb.continuousAt_fderiv (by simp)).comp (x := p) fst
  exact hd.clm_comp (continuousAt_snd.clm_comp (hb.continuousAt.comp (x := p) fst))

theorem second_inverse (s : Stable l K m M H h) :
    TendstoUniformlyOn (fun i => hessian (undo (H i))) (hessian (undo h)) l (cylinder K) := by
  have he := Geometry.compact_composition (Y := Row X × Hess X ℝ) (Z := Hess X (ℝ × X))
    (isCompact_Icc.prod s.compact) (uniform_pair s.eval_first s.eval_second)
    (s.continuous_first.prodMk s.continuous_second)
    (fun p => second p.1 p.2)
    (fun z hz => second_cont (p := (fderiv ℝ h (undo h z), hessian h (undo h z)))
      (s.ref.positive (s.ref.maps hz)).2)
  exact (he.congr_right (fun _ hz => (s.ref.inverse_jet hz).2.symm)).congr
    (s.app.mono fun _ hi _ hz => (hi.inverse_jet hz).2.symm)

end Stable
end Vacuum.Clock
