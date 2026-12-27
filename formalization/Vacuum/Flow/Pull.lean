module

public import Vacuum.Flow.Regular

/-!
# Evaluation along moving rays in the optical chart

The angular point can move. The clock of the chart has not yet
changed, so separation of the two sides is exact.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


open Band
variable {K : Set X} {S : Set Y} {T : Set (ℝ × X)} {σ r A : ℝ}
    {f : ℝ × X → E} {F : ι → ℝ × X → E}
    {u : ℝ × X → ℝ × Y} {U : ι → ℝ × X → ℝ × Y}
    {g : ℝ × Y → V} {G : ι → ℝ × Y → V}

structure Sliced (K : Set X) (S : Set Y) (u : ℝ × X → ℝ × Y) : Prop where
  maps : MapsTo u (cylinder K) (cylinder S)
  time : ∀ z ∈ cylinder K, (u z).1 = z.1

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem Sliced.away (h : Sliced K S u) (r t : ℝ) :
    MapsTo u {z ∈ cylinder K | t ≤ dist z.1 r} {w ∈ cylinder S | t ≤ dist w.1 r} :=
  fun _ hz => ⟨h.maps hz.1,(h.time _ hz.1).symm ▸ hz.2⟩

theorem Sliced.pull {B D : ℝ} (hu : Sliced K S u)
    (h : PowerBound S A 0 σ (fun _ => r) g)
    (hk : PowerBound K B 0 σ (fun _ => r) (fderiv ℝ u))
    (hd : ∀ z ∈ cylinder K, DifferentiableAt ℝ u z)
    (hb : ∀ z ∈ cylinder K, ‖fderiv ℝ u z‖ ≤ D) (hD : 0 ≤ D) :
    PowerBound K (D*A) 0 σ (fun _ => r) (g ∘ u) := by
  have hg : ∀ z ∈ cylinder K, z.1 ≠ r → DifferentiableAt ℝ g (u z) :=
    fun z hz hn => h.classical _ (hu.maps hz) (by rw [hu.time _ hz];exact hn)
  refine ⟨hk.convex,mul_nonneg hD h.nonneg,le_rfl,h.pos,h.subunit,hk.graph,
    h.cont.comp (fun _ hz => (hd _ hz).continuousAt.continuousWithinAt) hu.maps,
    fun z hz hn => (hg _ hz hn).comp z (hd _ hz),?_⟩
  intro z hz hn
  have hw := h.bound _ (hu.maps hz) (show (u z).1 ≠ r by rw [hu.time _ hz];exact hn)
  rw [hu.time _ hz] at hw
  rw [fderiv_comp _ (hg _ hz hn) (hd _ hz),mul_assoc,mul_comm D]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hw (hb _ hz) (norm_nonneg _) ((norm_nonneg _).trans hw))


theorem sliced_limit [NeBot l] {B : ℝ}
    (h : GraphLimit l S A 0 σ (fun _ _ => r) (fun _ => r) G g)
    (k : TwoJets l K B 0 σ (fun _ _ => r) (fun _ => r) U u)
    (hu : Sliced K S u) (hU : ∀ᶠ i in l, Sliced K S (U i)) :
    ∃ D, GraphLimit l K D 0 σ (fun _ _ => r) (fun _ => r)
      (fun i => G i ∘ U i) (g ∘ u) := by
  obtain ⟨_,hu'⟩ := k.values_limit
  have hk : IsCompact (cylinder K) := isCompact_Icc.prod hu'.compact
  have hv := Clock.compose (isCompact_Icc.prod h.compact) h.ref.cont h.uniform hu'.uniform
    hu.maps (hU.mono fun _ hi => hi.maps)
  obtain ⟨R,hR,hb,hB⟩ := range_bound hk k.gradient.ref.cont k.gradient.uniform
  refine ⟨R*A,hu'.compact,hu.pull h.ref k.gradient.ref k.ref hb hR.le,?_,?_,
    k.gradient.shift,fun _ _ => hv.mono (fun _ hz => hz.1),?_⟩
  · filter_upwards [hU,h.app,k.gradient.app,k.smooth,hB] with i hi ha hg he hd
    exact hi.pull ha hg (fun z hz => (he _ hz).differentiableAt (by simp)) hd hR.le
  · filter_upwards [hU,h.smooth,k.smooth] with i hi ha hb z hz
    exact (ha _ (hi.maps hz)).comp z (hb _ hz)
  intro t ht
  let L := {z ∈ cylinder K | t ≤ dist z.1 r}
  have hL : IsCompact L := Clock.closed_away hu'.compact hu'.ref.graph le_rfl t
  have hS := Clock.closed_away h.compact h.ref.graph le_rfl t
  have hLK : L ⊆ cylinder K := fun _ hz => hz.1
  have hc := (h.derivative t ht).continuousOn
    (by
      apply Eventually.frequently
      filter_upwards [h.regular] with i hi
      exact hi.mono fun _ hz => hz.1)
  have he := Clock.compose hS hc (h.derivative t ht) (hu'.uniform.mono hLK) (hu.away r t)
    (hU.mono fun _ hi => hi.away r t)
  have hh := Geometry.compact_composition hL (uniform_pair he (k.gradient.uniform.mono hLK))
    ((hc.comp (hu'.ref.cont.mono hLK) (hu.away r t)).prodMk (k.gradient.ref.cont.mono hLK))
    (fun p => p.1.comp p.2) (fun _ _ => (continuous_fst.clm_comp continuous_snd).continuousAt)
  apply (hh.congr_right (g := fderiv ℝ (g ∘ u)) ?_).congr
  · filter_upwards [hU,h.smooth,k.smooth] with i hi ha hb z hz
    exact (fderiv_comp _ ((ha _ (hi.maps hz.1)).differentiableAt (by simp))
      ((hb _ hz.1).differentiableAt (by simp))).symm
  · intro z hz
    have hn := dist_pos.mp (ht.trans_le (hu.away r t hz).2)
    exact (fderiv_comp _ (h.ref.classical _ (hu.maps hz.1) hn) (k.ref _ hz.1)).symm

end Vacuum.Flow
