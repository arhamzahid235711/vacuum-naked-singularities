module

public import Vacuum.Clock.Uniform

/-!
# The moving graph in the affine chart

A fixed tube around the affine front pulls back to a comparable tube
in the original variables. The two directions of comparison use
different slope bounds.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Clock
open Band

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {m M L : ℝ} {h : ℝ × X → ℝ} {c : X → ℝ} {z : ℝ × X}

def imageCut (h : ℝ × X → ℝ) (c : X → ℝ) (x : X) := h (c x,x)

def InRange (K : Set X) (c : X → ℝ) : Prop := ∀ x ∈ K, c x ∈ Icc (0:ℝ) 1

def LipschitzCut (K : Set X) (L : ℝ) (c : X → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, dist (c x) (c y) ≤ L * dist x y

theorem Valid.graph (H : Valid K m M h) (hc : InRange K c)
    (hl : LipschitzCut K L c) : LipschitzCut K (M * max L 1) (imageCut h c) := by
  intro x hx y hy
  apply (H.lip (z := (c x,x)) (w := (c y,y)) ⟨hc x hx,hx⟩ ⟨hc y hy,hy⟩).trans
  rw [mul_assoc,Prod.dist_eq]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans H.large)
  rw [max_mul_of_nonneg _ _ dist_nonneg,one_mul]
  exact max_le_max (hl x hx y hy) le_rfl

theorem Valid.scales (H : Valid K m M h) (hc : InRange K c) (hz : z ∈ cylinder K) :
    m * dist (undo h z).1 (c (undo h z).2) ≤ dist z.1 (imageCut h c z.2) ∧
    dist z.1 (imageCut h c z.2) ≤ M * dist (undo h z).1 (c (undo h z).2) := by
  have hu := H.maps hz
  have hw : (c (undo h z).2,(undo h z).2) ∈ cylinder K :=
    ⟨hc _ hu.2,hu.2⟩
  have hl := H.lower hu hw rfl
  have hh := H.lip hu hw
  rw [dist_prod_same_right,H.fst hz] at hl hh
  rw [H.snd hz] at hl hh ⊢
  exact ⟨hl,hh⟩

theorem Valid.separate (H : Valid K m M h) (hc : InRange K c) (hz : z ∈ cylinder K)
    (hne : z.1 ≠ imageCut h c z.2) :
    (undo h z).1 ≠ c (undo h z).2 := by
  intro he
  have h := (H.scales hc hz).2
  rw [he,dist_self,mul_zero] at h
  exact (dist_pos.mpr hne).not_ge h


theorem Valid.weight (H : Valid K m M h) (hc : InRange K c) (hz : z ∈ cylinder K)
    (hne : z.1 ≠ imageCut h c z.2) {σ : ℝ} (hs : σ ≤ 1) :
    dist (undo h z).1 (c (undo h z).2) ^ (σ - 1) ≤
      M ^ (1-σ) * dist z.1 (imageCut h c z.2) ^ (σ - 1) := by
  have hM := zero_lt_one.trans_le H.large
  have hw := Real.rpow_le_rpow_of_nonpos (div_pos (dist_pos.mpr hne) hM)
    ((div_le_iff₀' hM).mpr (H.scales hc hz).2) (sub_nonpos.mpr hs)
  rwa [Real.div_rpow dist_nonneg hM.le,div_eq_inv_mul,← Real.rpow_neg hM.le,
    neg_sub] at hw

variable {ι V : Type*} {l : Filter ι} {H : ι → ℝ × X → ℝ} {d : ι → X → ℝ}

theorem Stable.graph (s : Stable l K m M H h) (hc : InRange K c)
    (hd : ∀ᶠ i in l, InRange K (d i)) (hu : TendstoUniformlyOn d c l K) :
    TendstoUniformlyOn (fun i => imageCut (H i) (d i)) (imageCut h c) l K := by
  have hM := zero_lt_one.trans_le s.ref.large
  apply tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hd,tendstoUniformlyOn_iff.mp hu _ (div_pos (half_pos he) hM),
    tendstoUniformlyOn_iff.mp s.value _ (half_pos he)] with i hi hu' hv x hx
  have hh : (d i x,x) ∈ cylinder K := ⟨hi x hx,hx⟩
  have hw := s.ref.lip (z := (c x,x)) ⟨hc _ hx,hx⟩ hh
  rw [dist_prod_same_right] at hw
  exact (dist_triangle _ (h (d i x,x)) _).trans_lt
    ((add_lt_add (hw.trans_lt ((lt_div_iff₀' hM).mp (hu' x hx)))
    (hv _ hh)).trans_eq (add_halves ε))

omit [NormedSpace ℝ X] in
theorem closed_away (hk : IsCompact K) (hl : LipschitzCut K L c) (hL : 0 ≤ L) (r : ℝ) :
    IsCompact {z ∈ cylinder K | r ≤ dist z.1 (c z.2)} := by
  have hc : LipschitzOnWith ⟨L,hL⟩ c K := LipschitzOnWith.of_dist_le_mul
    (fun _ hx _ hy => hl _ hx _ hy)
  have hh : IsCompact (cylinder K) := isCompact_Icc.prod hk
  have hu : ContinuousOn (fun z : ℝ × X => dist z.1 (c z.2)) (cylinder K) :=
    continuous_dist.comp_continuousOn ((continuousOn_fst (s := cylinder K)).prodMk
      (hc.continuousOn.comp continuousOn_snd (fun _ hz => hz.2)))
  exact hh.of_isClosed_subset (hu.preimage_isClosed_of_isClosed hh.isClosed isClosed_Ici)
    (fun _ hz => hz.1)


theorem Stable.separated (s : Stable l K m M H h) (hc : InRange K c) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, MapsTo (undo (H i))
      {z ∈ cylinder K | r ≤ dist z.1 (imageCut h c z.2)}
      {z ∈ cylinder K | r / 2 / M ≤ dist z.1 (c z.2)} := by
  have hM := zero_lt_one.trans_le s.ref.large
  filter_upwards [s.app,tendstoUniformlyOn_iff.mp s.value _ (half_pos hr)] with i hi he z hz
  refine ⟨hi.maps hz.1,(div_le_iff₀' hM).mpr ?_⟩
  have hp : dist (imageCut h c z.2) (imageCut (H i) c z.2) < r/2 :=
    he _ ⟨hc _ hz.1.2,hz.1.2⟩
  apply le_trans _ (hi.scales hc hz.1).2
  linarith [hz.2,dist_triangle_right z.1 (imageCut h c z.2) (imageCut (H i) c z.2)]

theorem Stable.pull_off [NormedAddCommGroup V] [NeBot l]
    {f : ℝ × X → V} {F : ι → ℝ × X → V}
    (s : Stable l K m M H h) (hc : InRange K c)
    (hl : LipschitzCut K L c) (hL : 0 ≤ L)
    (ha : ∀ᶠ i in l, ContinuousOn (F i) (cylinder K))
    (hf : OffGraph l K c F f) :
    OffGraph l K (imageCut h c) (fun i => F i ∘ undo (H i)) (f ∘ undo h) := by
  intro r hr
  have hM := zero_lt_one.trans_le s.ref.large
  have ht := hf _ (div_pos (half_pos hr) hM)
  have hh := ht.continuousOn
    (ha.mono fun _ hi => hi.mono (show {z ∈ cylinder K | r / 2 / M ≤ dist z.1 (c z.2)}
        ⊆ cylinder K from fun _ hz => hz.1)).frequently
  refine compose (closed_away s.compact hl hL _) hh ht
    (s.inverse.mono (fun _ hz => hz.1)) ?_ (s.separated hc hr)
  intro z hz
  exact ⟨s.ref.maps hz.1,(div_le_iff₀' hM).mpr
    ((half_le_self hr.le).trans (hz.2.trans (s.ref.scales hc hz.1).2))⟩

end Vacuum.Clock
