module

public import Vacuum.Clock.Power

/-!
# Off-front passage for a moving affine change of variables

The evaluation points and the inverse clock derivatives vary together.
The limiting Hessian need be continuous only away from the cut. That
continuity follows here from convergence on closed separated sets.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Clock.Stable
open Band

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {K : Set X} {m M A L σ : ℝ} {h : ℝ × X → ℝ} {z : ℝ × X}
    {c : X → ℝ} {g : ℝ × X → E} {d : ι → X → ℝ} {G : ι → ℝ × X → E}
    {H : ι → ℝ × X → ℝ}

theorem eval_gradient (s : Stable l K m M H h) (q : TwoJets l K A L σ d c G g) :
    TendstoUniformlyOn (fun i => fderiv ℝ (G i) ∘ undo (H i))
      (fderiv ℝ g ∘ undo h) l (cylinder K) :=
  compose (isCompact_Icc.prod s.compact) q.gradient.ref.cont q.gradient.uniform
    s.inverse s.ref.maps (s.app.mono fun _ hi => hi.maps)

theorem gradient [CompleteSpace X] (s : Stable l K m M H h) (q : TwoJets l K A L σ d c G g) :
    TendstoUniformlyOn (fun i => fderiv ℝ (G i ∘ undo (H i)))
      (fderiv ℝ (g ∘ undo h)) l (cylinder K) := by
  have hh := Geometry.compact_composition (isCompact_Icc.prod s.compact)
    (uniform_pair (s.eval_gradient q) s.first_inverse)
    ((q.gradient.ref.cont.comp s.continuous s.ref.maps).prodMk s.ref.grad_cont)
    (fun p => p.1.comp p.2) (fun _ _ =>
      (continuous_fst.clm_comp continuous_snd).continuousAt)
  exact (hh.congr_right (fun _ hz => (s.ref.germ hz).eq_of_nhds.symm)).congr
    (s.app.mono fun _ hi _ hz => (hi.germ hz).eq_of_nhds.symm)

theorem hessians [FiniteDimensional ℝ X] [NeBot l]
    (s : Stable l K m M H h) (q : TwoJets l K A L σ d c G g) :
    OffGraph l K (imageCut h c) (fun i => hessian (G i ∘ undo (H i)))
      (hessian (g ∘ undo h)) := by
  let _ := FiniteDimensional.completeSpace ℝ X
  intro r hr
  let T := {z ∈ cylinder K | r ≤ dist z.1 (imageCut h c z.2)}
  have hM := zero_lt_one.trans_le s.ref.large
  have hL := q.gradient.ref.lip
  have hk : IsCompact T := closed_away s.compact
    (s.ref.graph q.cut q.gradient.ref.graph) (by positivity) r
  have hs : T ⊆ cylinder K := fun _ hz => hz.1
  have hf := s.pull_off q.cut q.gradient.ref.graph hL q.gradient.regular
    q.gradient.derivative r hr
  have hc := hf.continuousOn (by
    apply Eventually.frequently
    filter_upwards [s.app,q.gradient.regular] with i hi hg
    exact hg.comp (fun _ hz => (hi.inverse_reg (hs hz)).continuousAt.continuousWithinAt)
      (fun _ hz => hi.maps (hs hz)))
  have ha := (s.eval_gradient q).mono hs
  have hb := (uniform_pair (V := Hess X (ℝ × X)) s.first_inverse s.second_inverse).mono hs
  have he := Geometry.compact_composition (Y := Oper (ℝ × X) E × Oper (ℝ × X) (ℝ × X))
    (Z := Hess X E) hk (uniform_pair (uniform_pair (V := Hess X E) ha hf) hb)
    ((((q.gradient.ref.cont.comp s.continuous s.ref.maps).mono hs).prodMk hc).prodMk
      ((s.ref.grad_cont.prodMk s.ref.hess_cont).mono hs))
    chain (fun _ _ => chain_cont.continuousAt)
  have hl := he.congr_right (g := hessian (g ∘ undo h)) (by
    intro z hz
    have hn := (dist_pos.mp (hr.trans_le hz.2))
    exact (s.ref.twice hz.1 (q.gradient.ref.classical _ (s.ref.maps hz.1)
      (s.ref.separate q.cut hz.1 hn))).fderiv.symm)
  apply hl.congr
  filter_upwards [s.app,q.gradient.smooth] with i hi hg z hz
  exact (hi.twice hz.1 ((hg _ (hi.maps hz.1)).differentiableAt (by simp))).fderiv.symm

end Vacuum.Clock.Stable
