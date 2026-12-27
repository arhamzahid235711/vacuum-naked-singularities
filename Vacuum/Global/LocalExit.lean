module

public import Vacuum.Global.Pushforward
public import Vacuum.Global.FlowCover

/-!
# Four null segments exclude a timelike first exit (MS-5h)

The only completeness input is (NC) for the physical interior. An arbitrary
solution is selected at each null initial tangent. Its continuous dependence,
the lifting of extension-coordinate null fields, the geodesic equation in
the image and the small-time estimates are all proved separately.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global.PhysicalAtlas

variable {X P I Y : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
  {A : PhysicalAtlas X P I} {φ : OpenPartialHomeomorph X Y}
  {e : OpenPartialHomeomorph Y R4} {D : CoordinateData}

namespace NC

/-- Select a future trajectory at each future null tangent. The value
at any other vector is deliberately unused. -/
def orbit (h : A.NC) (p : P) : ℝ → P := by
  classical
  exact if hn : A.Null p then Classical.choose (h p hn) else fun _ => p

theorem initial (h : A.NC) (p : P) : h.orbit p 0 = p := by
  classical
  unfold orbit
  by_cases hn : A.Null p
  · rw [dite_eq_left hn]
    exact (Classical.choose_spec (h p hn)).1
  rw [dite_eq_right hn]

theorem solves (h : A.NC) {p : P} (hp : A.Null p) : A.Geodesic (Ici 0) (h.orbit p) := by
  classical
  rw [orbit, dite_eq_left hp]
  exact (Classical.choose_spec (h p hp)).2

end NC

namespace Comparison
variable [T2Space P] (h : A.Comparison φ e D) (hNC : A.NC)

include h hNC

/-- Construct the required family over the image only. All times are
allowed. No regularity is needed for any geodesic starting at a missing
point in the extension. -/
theorem flows {q : Y} {Z : Fin 4 → R4 → R4} {R C : ℝ}
    (hZ : ∀ y ∈ closedBall (e q) R, ‖D.Γ y‖ ≤ C ∧
      ∀ i, ContinuousAt (Z i) y ∧ D.null y (Z i y)) :
    ∃ F, ChartFlows e q φ.target R C Z F := by
  let S := {x | x ∈ φ.target ∧ x ∈ e.source ∧ ‖e x - e q‖ < R}
  let p (i : Fin 4) (x : Y) := A.lift φ e (φ.symm x) (Z i (e x))
  let G (i : Fin 4) (x : Y) := hNC.orbit (p i x)
  let F (i : Fin 4) (x : Y) := φ ∘ A.π ∘ G i x
  have hB (x : Y) (hx : x ∈ S) : e x ∈ closedBall (e q) R := by
    rw [mem_closedBall, dist_eq_norm]
    exact hx.2.2.le
  have hs (x : Y) (hx : x ∈ S) : φ (φ.symm x) ∈ e.source := by
    rw [φ.right_inv hx.1]
    exact hx.2.1
  have hG (i : Fin 4) (x : Y) (hx : x ∈ S) : A.Geodesic (Ici 0) (G i x) := by
    apply hNC.solves
    apply h.lift_null (hs x hx)
    rw [φ.right_inv hx.1]
    exact ((hZ _ (hB x hx)).2 i).2
  have h₀ (i : Fin 4) (x : Y) : G i x 0 = p i x := hNC.initial _
  have hC (i : Fin 4) : ContinuousOn (p i) S := by
    intro x hx
    have hleft : ContinuousAt φ.symm x := φ.symm.continuousAt hx.1
    have hright := ((hZ _ (hB x hx)).2 i).1.comp (f := e) (e.continuousAt hx.2.1)
    exact ((h.continuous_lift (hs x hx) (Z i (e x))).comp
      (f := fun y => (φ.symm y, Z i (e y))) (hleft.prodMk hright)).continuousWithinAt
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i x hxt hxs hxr
    have he := h.lift_eval (hs x ⟨hxt,hxs,hxr⟩) (Z i (e x))
    change φ (A.π (G i x 0)) = x
    rw [h₀]
    unfold p
    rw [he.1, φ.right_inv hxt]
  · intro i x _ _ _ t _
    exact φ.map_source (h.src _)
  · intro i
    have hc : ContinuousOn (fun x => G i x 0) S := (hC i).congr fun x _ => h₀ i x
    have hcG := continuous_geodesics (hG i) hc
    exact (h.continuous.comp A.continuous_projection).comp_continuousOn hcG
  · intro i x hxt hxs hxr
    have hx : x ∈ S := ⟨hxt,hxs,hxr⟩
    have hg := hG i x hx
    let v := A.push φ e ∘ G i x
    let a := fun t => D.acceleration (e (F i x t)) (v t)
    refine ⟨v, a, ⟨(h.continuous.comp A.continuous_projection).comp_continuousOn hg.cont,
      fun _ ht hy => (h.map_geodesic hg ht hy).1,
      fun _ ht hy => (h.map_geodesic hg ht hy).2, ?_⟩, ?_⟩
    · intro t _ _ hd
      have hy : e (F i x t) ∈ closedBall (e q) R := by
        rw [mem_closedBall, dist_eq_norm]
        exact hd
      exact CoordinateData.acceleration_bound (hZ _ hy).1 (v t)
    · unfold v
      rw [Function.comp_apply, h₀]
      exact (h.lift_eval (hs x hx) (Z i (e x))).2

variable [T2Space Y]

/-- **MS-5h, local form.** An open isometric image of the complete
physical interior cannot lose the endpoint of a future timelike germ
whose strict past lies in that image. -/
theorem no_timelike_exit {q : Y} (hq : q ∈ e.source)
    (hr : ∀ y ∈ e.target, D.RegularAt y)
    {γ : ℝ → Y} (hγ : γ 0 = q) (hc : ContinuousAt γ 0)
    (hprev : ∀ᶠ t in 𝓝[<] (0 : ℝ), γ t ∈ φ.target)
    {u : R4} (hvel : HasDerivAt (e ∘ γ) u 0) (hu : D.timelike (e q) u) :
    q ∈ φ.target := by
  obtain ⟨B,Z,R,C,hB,hR,hC,hball,hcol,hZ⟩ :=
    CoordinateData.launch_data e.open_target (e.map_source hq) hr hu
  obtain ⟨F,hF⟩ := h.flows hNC hZ
  apply hF.no_first_exit B hq hC hR hball
    (fun i => ((hZ _ (mem_closedBall_self hR.le)).2 i).1) hcol γ hγ hc hprev
  rw [hB]
  exact hvel

end Comparison
end Vacuum.Global.PhysicalAtlas
