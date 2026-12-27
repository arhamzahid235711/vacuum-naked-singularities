module

public import Vacuum.Flow.Push

/-!
# Postcomposition near a compact range

Application of the inverse metric is local to the open set of invertible
forms. Compactness puts all the late images inside the same open set.
There is no demand for a smooth inverse at degenerate forms.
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

variable {φ : E → V}

def post (φ : E → V) (f : ℝ → X → E) (t : ℝ) (x : X) := φ (f t x)

def Along (n : ℕ) (a b : ℝ) (S : Set X) (f : ℝ → X → E) (φ : E → V) :=
  ∀ z ∈ strip a b S, ContDiffAt ℝ n φ (Function.uncurry f z)

omit [NormedSpace ℝ X] in
theorem Base.along (h : Base l a b S F f) (hk : IsCompact S)
    (hc : Along n a b S f φ) : ∀ᶠ i in l, Along n a b S (F i) φ := by
  let O := {y | ContDiffAt ℝ n φ y}
  have ho : IsOpen O := isOpen_iff_mem_nhds.mpr
    (fun _ hy => ContDiffAt.eventually (show ContDiffAt ℝ n φ _ from hy) (by simp))
  have hi : MapsTo (Function.uncurry f) (strip a b S) O := fun _ hz => hc _ hz
  obtain ⟨δ,hδ,hr⟩ := ((isCompact_Icc.prod hk).image_of_continuousOn
    h.ref).exists_thickening_subset_open ho hi.image_subset
  filter_upwards [tendstoUniformlyOn_iff.mp h.limit _ hδ] with i hi z hz
  exact hr (mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hz,
    (dist_comm _ _).trans_lt (hi z hz)⟩)

omit [NormedSpace ℝ X] in
theorem Base.smooth (h : Base l a b S F f) (hk : IsCompact S)
    (hc : Along n a b S f φ) :
    Base l a b S (fun i => post φ (F i)) (post φ f) := by
  refine ⟨fun _ hz => (hc _ hz).continuousAt.comp_continuousWithinAt (h.ref _ hz),?_,?_⟩
  · filter_upwards [h.app,h.along hk hc] with i hi hh z hz
    exact (hh z hz).continuousAt.comp_continuousWithinAt (hi _ hz)
  · exact Geometry.compact_composition (isCompact_Icc.prod hk) h.limit h.ref
      φ (fun _ hz => (hc _ hz).continuousAt)

def jacobian (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (φ : E → V)
    (p : E × (X →L[ℝ] E)) := (φ p.1,(fderiv ℝ φ p.1).comp p.2)

theorem Along.next (hc : Along (n+1) a b S f φ) :
    Along n a b S (first f) (jacobian X φ) := by
  intro z hz
  have hl : (n:WithTop ℕ∞) + 1 ≤ ((n+1:ℕ):WithTop ℕ∞) := by simp
  have hp : ContDiffAt ℝ n Prod.fst (first f z.1 z.2) := contDiffAt_fst
  have he : ContDiffAt ℝ (n+1:ℕ) φ (Prod.fst (first f z.1 z.2)) := hc _ hz
  exact ((he.of_le (le_trans le_self_add hl)).comp _ hp).prodMk
    (((he.fderiv_right hl).comp _ hp).clm_comp contDiffAt_snd)

theorem Along.active (hc : Along (n+1) a b S f φ) (hf : Active a b S f) :
    Active a b S (post φ f) ∧
      Agree a b S (post (jacobian X φ) (first f)) (first (post φ f)) := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) (z : X) (hz : z ∈ S) :
      ∀ᶠ y in 𝓝 z, HasFDerivAt (post φ f t) (jacobian X φ (first f t y)).2 y := by
    have hd := hf t ht z hz
    filter_upwards [hd,hd.self_of_nhds.continuousAt.eventually
      ((hc (t,z) ⟨ht,hz⟩).eventually (by simp))] with y hy he
    exact (he.differentiableAt (by norm_cast)).hasFDerivAt.comp y hy.hasFDerivAt
  exact ⟨fun t ht z hz => (hh t ht z hz).mono fun _ hy => hy.differentiableAt,
    fun t ht z hz => (hh t ht z hz).mono fun _ hy => Prod.ext rfl hy.fderiv.symm⟩

theorem Jets.smooth (h : Jets l a b S n F f) (hk : IsCompact S)
    (hc : Along n a b S f φ) :
    Jets l a b S n (fun i => post φ (F i)) (post φ f) := by
  induction n generalizing E V with
  | zero => exact Jets.zero.mpr (h.base.smooth hk hc)
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3⟩ := Jets.succ.mp h
    have hr := hc.active h1
    have ha := ((h0.along hk hc).and h2).mono fun _ hi => hi.1.active hi.2
    exact Jets.succ.mpr ⟨h0.smooth hk hc,hr.1,ha.mono (fun _ hi => hi.1),
      (ih h3 hc.next).congr hr.2 (ha.mono fun _ hi => hi.2)⟩

end Vacuum.Flow
