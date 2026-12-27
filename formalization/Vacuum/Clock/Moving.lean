module

public import Vacuum.Clock.Passage

/-!
# Full two-jet transfer to the moving chart

The cut need lie strictly inside the target interval only for the
limit. The repaired crossings stay inside by compactness. All data
and estimates on the right of the implication are consequences of the
fixed-coordinate hypotheses and the forward clock.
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

theorem stays_inside (s : Stable l K m M H h) (q : TwoJets l K A L σ d c G g)
    (hc : ∀ x ∈ K, imageCut h c x ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ i in l, InRange K (imageCut (H i) (d i)) := by
  have hM := zero_lt_one.trans_le s.ref.large
  have hL := q.gradient.ref.lip
  have hf : LipschitzOnWith ⟨M*max L 1,by positivity⟩ (imageCut h c) K :=
    LipschitzOnWith.of_dist_le_mul (fun _ hx _ hy => s.ref.graph q.cut
      q.gradient.ref.graph _ hx _ hy)
  obtain ⟨δ,hδ,hd⟩ := (s.compact.image_of_continuousOn hf.continuousOn
    ).exists_thickening_subset_open isOpen_Ioo (image_subset_iff.mpr hc)
  have hh := s.graph q.cut q.cuts q.gradient.shift
  filter_upwards [tendstoUniformlyOn_iff.mp hh δ hδ] with i hi x hx
  exact Ioo_subset_Icc_self (hd (mem_thickening_iff.mpr
    ⟨_,mem_image_of_mem _ hx,(dist_comm _ _).trans_lt (hi x hx)⟩))

/-- A forward clock with two converging jets suffices. In particular
the power is the same in the optical and affine variables. -/
theorem moving [FiniteDimensional ℝ X] [NeBot l] (s : Stable l K m M H h)
    (q : TwoJets l K A L σ d c G g) (hc : ∀ x ∈ K, imageCut h c x ∈ Ioo (0:ℝ) 1) :
    ∃ B, TwoJets l K B (M*max L 1) σ (fun i => imageCut (H i) (d i))
      (imageCut h c) (fun i => G i ∘ undo (H i)) (g ∘ undo h) := by
  let _ := FiniteDimensional.completeSpace ℝ X
  have hk : IsCompact (cylinder K) := isCompact_Icc.prod s.compact
  obtain ⟨R,hr,hg,hG⟩ := range_bound hk q.gradient.ref.cont q.gradient.uniform
  obtain ⟨S,_,hi,hI⟩ := range_bound hk s.ref.grad_cont s.first_inverse
  obtain ⟨T,ht,hj,hJ⟩ := range_bound (E := Hess X (ℝ × X)) hk
    s.ref.hess_cont s.second_inverse
  have h0 : InRange K (imageCut h c) := fun x hx => Ioo_subset_Icc_self (hc _ hx)
  have h1 := s.stays_inside q hc
  refine ⟨R*T + A*M^(1-σ)*S^2,h0,h1,?_,?_,?_,s.compact,
    s.ref.transfer q.cut h0 q.gradient.ref hr.le ht.le hg hi hj,?_,?_,
    s.graph q.cut q.cuts q.gradient.shift,?_,s.hessians q⟩
  · exact fun z hz => (q.ref _ (s.ref.maps hz)).comp z
      ((s.ref.inverse_reg hz).differentiableAt (by norm_num))
  · filter_upwards [q.smooth,s.app] with i hu hv z hz
    exact (hu _ (hv.maps hz)).comp z ((hv.inverse_reg hz).of_le (by norm_num))
  · obtain ⟨_,hv⟩ := q.values_limit
    exact fun _ _ => (compose hk hv.ref.cont hv.uniform s.inverse s.ref.maps
      (s.app.mono fun _ hi => hi.maps)).mono fun _ hz => hz.1
  · filter_upwards [s.app,h1,q.cuts,q.gradient.app,hG,hI,hJ] with i hu hv hc hp hg hi hj
    exact hu.transfer hc hv hp hr.le ht.le hg hi hj
  · filter_upwards [s.app,q.gradient.smooth] with i hu hv z hz
    exact hu.smooth hz (hv _ (hu.maps hz))
  · exact fun _ _ => (s.gradient q).mono fun _ hz => hz.1

end Vacuum.Clock.Stable
