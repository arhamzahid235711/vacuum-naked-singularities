module

public import Vacuum.Global.BridgeRestart

/-!
# Lifting one isometric chart formula to the two full atlases

Restrict the local diffeomorphism to the neighborhood of established
jets. The transition identities imply the isometry in every pair of
ambient charts, including those outside the chosen construction.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Ambient X I} {N : Ambient Y J} {i : I} {j : J}
  {r : X} {L : X → ℝ} {V : Set X} {f : X → Y} {H : R4 → R4}

def through (M : Ambient X I) (N : Ambient Y J) (i : I) (j : J)
    (e : OpenPartialHomeomorph R4 R4) : OpenPartialHomeomorph X Y :=
  (M.base i).trans (e.trans (N.base j).symm)

theorem through_image {e : OpenPartialHomeomorph R4 R4}
    (h : ∀ x ∈ e.source, IsometryJet (M.data i) (N.data j) e x) :
    M.LocalImage N (M.through N i j e) := by
  intro k l x hx hk hl
  let φ := M.through N i j e
  have hi : x ∈ (M.base i).source := hx.1
  have he : M.base i x ∈ e.source := hx.2.1
  have he' : e (M.base i x) ∈ (N.base j).target := hx.2.2
  have hj : φ x ∈ (N.base j).source := (N.base j).map_target he'
  have h₁ := M.change k i x hk hi
  have h₂ := h (M.base i x) he
  have h₃ := N.change j l (φ x) hj hl
  let a : R4 → R4 := M.base i ∘ (M.base k).symm
  have h₀ : a (M.base k x) = M.base i x := congrArg (M.base i) ((M.base k).left_inv hk)
  have h₄ : N.base j (φ x) = e (M.base i x) := (N.base j).right_inv he'
  rw [h₄,← h₀] at h₃
  rw [← h₀] at h₂
  exact (h₁.compose h₂).compose h₃

theorem PastBridge.map (h : M.PastBridge i N j V f r L H)
    (hj : ∀ᶠ x in 𝓝 (M.base i r), IsometryJet (M.data i) (N.data j) H x) :
    ∃ e : OpenPartialHomeomorph X Y, r ∈ e.source ∧ M.LocalImage N e ∧
      ∀ᶠ x in 𝓝 r, L r < L x → f x = e x := by
  let p := M.base i r
  obtain ⟨J,hJ⟩ := hj.self_of_nhds.invertible
  have hd : HasFDerivAt H J.toContinuousLinearMap p := by
    rw [hJ]
    exact hj.self_of_nhds.deriv
  let B := h.smooth.toOpenPartialHomeomorph H hd (by norm_num)
  let S := {x | IsometryJet (M.data i) (N.data j) H x}
  let E := B.restr S
  have h₀ : p ∈ E.source := by
    rw [show E = B.restr S from rfl,OpenPartialHomeomorph.restr_source]
    exact ⟨h.smooth.mem_toOpenPartialHomeomorph_source hd (by norm_num),
      mem_interior_iff_mem_nhds.mpr hj⟩
  have he (x) (hx : x ∈ E.source) : IsometryJet (M.data i) (N.data j) E x := by
    rw [show E = B.restr S from rfl,OpenPartialHomeomorph.restr_source] at hx
    exact interior_subset hx.2
  refine ⟨M.through N i j E,⟨h.src,h₀,h.tgt⟩,through_image he,?_⟩
  filter_upwards [(M.base i).open_source.mem_nhds h.src,
    (M.base i).continuousAt h.src |>.tendsto.eventually h.equal] with x hx hv hl
  rw [(M.base i).left_inv hx] at hv
  obtain ⟨_,ht,heq⟩ := hv hl
  change f x = (N.base j).symm (H (M.base i x))
  rw [← heq,(N.base j).left_inv ht]

theorem LocalImage.localMap {e : OpenPartialHomeomorph X Y} (h : M.LocalImage N e) :
    M.LocalMapOn N e e.source :=
  fun _ hx => ⟨e,hx,h,EventuallyEq.rfl⟩

end Vacuum.Global.Ambient
