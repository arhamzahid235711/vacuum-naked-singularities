module

public import Vacuum.Global.Geodesic

/-!
# Tangent transport to an ambient comparison chart

The source covers the smooth physical interior. An embedding into an
extension is represented by an open partial homeomorphism whose source
is the entire physical space. One fixed extension chart suffices for
the local argument. Its overlap maps are oriented C² isometries.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.PhysicalAtlas

variable {X P I Y : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
  (A : PhysicalAtlas X P I) (φ : OpenPartialHomeomorph X Y)
  (e : OpenPartialHomeomorph Y R4)

/-- The base coordinate map on a physical chart. -/
def chartMap (i : I) : R4 → R4 := e ∘ φ ∘ (A.base i).symm

/-- Oriented C² isometric embedding, tested against the chosen ambient
chart. It is not assumed to preserve the connection separately. -/
structure Comparison (D : CoordinateData) : Prop where
  full : φ.source = univ
  jets : ∀ i x, x ∈ (A.base i).source → φ x ∈ e.source →
    IsometryJet (A.data i) D (A.chartMap φ e i) (A.base i x)

/-- Push forward a tangent vector using any chart meeting its base. -/
def push (p : P) : R4 :=
  let i := Classical.choose (A.bundle_cover p)
  fderiv ℝ (A.chartMap φ e i) (A.base i (A.π p)) (A.bundle i p).2

/-- Recover physical phase data from ambient coordinate velocity using
one specified physical chart. -/
def liftIn (i : I) (x : X) (w : R4) : P :=
  (A.bundle i).symm
    (A.base i x, (fderiv ℝ (A.chartMap φ e i) (A.base i x)).inverse w)

def lift (x : X) (w : R4) : P :=
  A.liftIn φ e (Classical.choose (A.cover x)) x w

variable {A φ e} {D : CoordinateData} {x : X} {i j : I} {p : P}

theorem chartMap_eval (φ : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph Y R4)
    (hi : x ∈ (A.base i).source) :
    A.chartMap φ e i (A.base i x) = e (φ x) := by
  rw [chartMap, Function.comp_apply, Function.comp_apply, (A.base i).left_inv hi]

namespace Comparison
variable (h : A.Comparison φ e D)
include h

theorem src (x : X) : x ∈ φ.source := by rw [h.full]; exact mem_univ _

theorem continuous : Continuous φ :=
  continuous_iff_continuousAt.mpr fun x => φ.continuousAt (h.src x)

theorem chain (hi : x ∈ (A.base i).source) (hj : x ∈ (A.base j).source)
    (hx : φ x ∈ e.source) (u : R4) :
    fderiv ℝ (A.chartMap φ e i) (A.base i x) u =
      fderiv ℝ (A.chartMap φ e j) (A.base j x)
        (fderiv ℝ (A.base j ∘ (A.base i).symm) (A.base i x) u) := by
  let ψ := A.base j ∘ (A.base i).symm
  have he : ψ (A.base i x) = A.base j x := by simp only [ψ, Function.comp_apply,
    (A.base i).left_inv hi]
  have hψ := (A.change i j x hi hj).deriv
  have hJ : HasFDerivAt (A.chartMap φ e j) (fderiv ℝ (A.chartMap φ e j) (A.base j x))
      (ψ (A.base i x)) := by rw [he]; exact (h.jets j x hj hx).deriv
  have hm : A.chartMap φ e i =ᶠ[𝓝 (A.base i x)] A.chartMap φ e j ∘ ψ := by
    have hs : (A.base i).symm (A.base i x) ∈ (A.base j).source := by
      rwa [(A.base i).left_inv hi]
    filter_upwards [((A.base i).symm.continuousAt ((A.base i).map_source hi)).preimage_mem_nhds
      ((A.base j).open_source.mem_nhds hs)] with z hz
    exact (chartMap_eval φ e (A := A) (i := j) (x := (A.base i).symm z) hz).symm
  have hg := (hJ.comp _ hψ).congr_of_eventuallyEq hm
  rw [hg.fderiv]
  rfl

theorem push_in (hi : p ∈ (A.bundle i).source) (hx : φ (A.π p) ∈ e.source) :
    A.push φ e p = fderiv ℝ (A.chartMap φ e i) (A.base i (A.π p)) (A.bundle i p).2 := by
  let j := Classical.choose (A.bundle_cover p)
  have hj : p ∈ (A.bundle j).source := Classical.choose_spec (A.bundle_cover p)
  exact (h.chain ((A.source j p).mp hj) ((A.source i p).mp hi) hx _).trans
    (congrArg _ (A.velocity j i p hj hi).symm)

theorem liftIn_eval (hi : x ∈ (A.base i).source) (hx : φ x ∈ e.source) (w : R4) :
    A.π (A.liftIn φ e i x w) = x ∧ A.push φ e (A.liftIn φ e i x w) = w := by
  let J := fderiv ℝ (A.chartMap φ e i) (A.base i x)
  let z := (A.base i x, J.inverse w)
  let p := A.liftIn φ e i x w
  have hz : z ∈ (A.bundle i).target := by
    rw [A.target]
    exact ⟨(A.base i).map_source hi, mem_univ _⟩
  have hp : p ∈ (A.bundle i).source := (A.bundle i).map_target hz
  have hcoord : A.bundle i p = z := (A.bundle i).right_inv hz
  have hπ : A.π p = x := (A.base i).injOn ((A.source i _).mp hp) hi
    ((A.fst i p hp).symm.trans (congrArg Prod.fst hcoord))
  have hpx : φ (A.π p) ∈ e.source := hπ.symm ▸ hx
  refine ⟨hπ, ?_⟩
  change A.push φ e p = w
  rw [h.push_in hp hpx, hπ, hcoord]
  change J (J.inverse w) = w
  exact ((h.jets i x hi hx).invertible.inverse_apply_eq.mp rfl).symm

theorem lift_eval (hx : φ x ∈ e.source) (w : R4) :
    A.π (A.lift φ e x w) = x ∧ A.push φ e (A.lift φ e x w) = w :=
  h.liftIn_eval (Classical.choose_spec (A.cover x)) hx w

theorem push_injective {p' : P} (hp : φ (A.π p) ∈ e.source)
    (hπ : A.π p = A.π p') (he : A.push φ e p = A.push φ e p') : p = p' := by
  obtain ⟨i,hi⟩ := A.bundle_cover p
  have hx := (A.source i p).mp hi
  have hi' := (A.source i p').mpr (hπ ▸ hx)
  have hp' : φ (A.π p') ∈ e.source := hπ ▸ hp
  rw [h.push_in hi hp, h.push_in hi' hp', ← hπ] at he
  apply (A.bundle i).injOn hi hi'
  exact Prod.ext (by rw [A.fst i p hi, A.fst i p' hi', hπ])
    ((h.jets i _ hx hp).invertible.bijective.1 he)

theorem lift_in (hi : x ∈ (A.base i).source) (hx : φ x ∈ e.source) (w : R4) :
    A.lift φ e x w = A.liftIn φ e i x w := by
  obtain ⟨hp,hw⟩ := h.lift_eval hx w
  obtain ⟨hp',hw'⟩ := h.liftIn_eval hi hx w
  exact h.push_injective (hp.symm ▸ hx) (hp.trans hp'.symm) (hw.trans hw'.symm)

theorem null_of_push (hp : φ (A.π p) ∈ e.source)
    (hn : D.null (e (φ (A.π p))) (A.push φ e p)) : A.Null p := by
  obtain ⟨i,hi⟩ := A.bundle_cover p
  have hx := (A.source i p).mp hi
  apply (A.null_iff hi).mpr
  apply (h.jets i _ hx hp).null_pull
  rw [chartMap_eval φ e hx, ← h.push_in hi hp]
  exact hn

theorem lift_null {w : R4} (hx : φ x ∈ e.source) (hn : D.null (e (φ x)) w) :
    A.Null (A.lift φ e x w) := by
  obtain ⟨hp,hw⟩ := h.lift_eval hx w
  apply h.null_of_push (hp.symm ▸ hx)
  rw [hp,hw]
  exact hn

/-- The inverse lift is continuous within the image in every overlap.
The selected physical chart in its definition need not vary continuously. -/
theorem continuous_lift (hx : φ x ∈ e.source) (w : R4) :
    ContinuousAt (Function.uncurry (A.lift φ e)) (x,w) := by
  obtain ⟨i,hi⟩ := A.cover x
  have hj := h.jets i x hi hx
  let b : X × R4 → R4 := A.base i ∘ Prod.fst
  let J := fderiv ℝ (A.chartMap φ e i)
  let z : X × R4 → R4 × R4 := fun y => (b y, (J (b y)).inverse y.2)
  have hb : ContinuousAt b (x,w) :=
    ((A.base i).continuousAt hi).comp (f := Prod.fst) continuousAt_fst
  have hjc : ContinuousAt (J ∘ b) (x,w) := hj.J_deriv.continuousAt.comp (f := b) hb
  have hcInv : ContinuousAt (ContinuousLinearMap.inverse ∘ (J ∘ b)) (x,w) :=
    (hj.invertible.contDiffAt_map_inverse (n := 1)).continuousAt.comp (f := J ∘ b) hjc
  have hc : ContinuousAt z (x,w) := hb.prodMk (hcInv.clm_apply continuousAt_snd)
  have ht : z (x,w) ∈ (A.bundle i).target := by
    rw [A.target]
    exact ⟨(A.base i).map_source hi, mem_univ _⟩
  apply (((A.bundle i).symm.continuousAt ht).comp (f := z) hc).congr_of_eventuallyEq
  have hf : ContinuousAt (Prod.fst : X × R4 → X) (x,w) := continuousAt_fst
  filter_upwards [hf.preimage_mem_nhds ((A.base i).open_source.mem_nhds hi),
    (h.continuous.continuousAt.comp (f := Prod.fst) hf).preimage_mem_nhds
      (e.open_source.mem_nhds hx)] with y hy hφy
  exact h.lift_in (x := y.1) (i := i) hy hφy y.2

/-- The affine geodesic equation in the extension coordinates, at an
arbitrary time where the image intersects that chart. -/
theorem map_geodesic {S : Set ℝ} {f : ℝ → P} {t : ℝ} (hf : A.Geodesic S f)
    (ht : t ∈ S) (hp : φ (A.π (f t)) ∈ e.source) :
    HasDerivWithinAt (e ∘ φ ∘ A.π ∘ f) (A.push φ e (f t)) S t ∧
    HasDerivWithinAt (A.push φ e ∘ f)
      (D.acceleration (e (φ (A.π (f t)))) (A.push φ e (f t))) S t := by
  obtain ⟨i,hi⟩ := A.bundle_cover (f t)
  have hx := (A.source i _).mp hi
  have hj := h.jets i _ hx hp
  let z := A.base i ∘ A.π ∘ f
  let v := fun u => (A.bundle i (f u)).2
  have he : ∀ᶠ u in 𝓝[S] t, f u ∈ (A.bundle i).source ∧ φ (A.π (f u)) ∈ e.source := by
    have hct : ContinuousWithinAt (φ ∘ A.π ∘ f) S t :=
      (h.continuous.comp A.continuous_projection).continuousAt.tendsto.comp
        (hf.cont t ht).tendsto
    exact Filter.Eventually.and ((hf.cont t ht).preimage_mem_nhdsWithin
      ((A.bundle i).open_source.mem_nhds hi)) (hct.preimage_mem_nhdsWithin
        (e.open_source.mem_nhds hp))
  obtain ⟨hpos,hvel⟩ := hj.geodesic (z := z) (v := v) rfl (hf.position i t ht hi)
    (hf.velocity i t ht hi)
  rw [h.push_in hi hp]
  rw [chartMap_eval φ e hx] at hvel
  refine ⟨hpos.congr_of_eventuallyEq ?_ (chartMap_eval φ e hx).symm,
    hvel.congr_of_eventuallyEq ?_ (h.push_in hi hp)⟩
  · exact he.mono fun u hu => (chartMap_eval φ e ((A.source i (f u)).mp hu.1)).symm
  · exact he.mono fun u hu => h.push_in hu.1 hu.2

end Comparison
end Vacuum.Global.PhysicalAtlas
