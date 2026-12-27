module

public import Vacuum.Global.AdapterCov
public import Vacuum.Global.AdapterScreen
public import Vacuum.Geometry.Launch

/-!
# From a vertex launch to the physical end

The frame on the sky is oriented once, at the launch point. Continuity
of the time orientation, the null constraint and nonvanishing of the
generator fix its future sign all along the launch. A level-set collar
at a positive cut supplies the physical starting germ.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry

variable {M : Lorentz} {T : Vec → Vec} {s : ℝ} {y : Label}

theorem launch_initial (C : Launch M) (hy : y ∈ C.U)
    (ht : M.g C.o (T C.o) (C.E timeAxis) < 0) (ho : Oriented M T) :
    M.g (C.σ (0,y)) (T (C.σ (0,y))) (C.K (0,y)) < 0 := by
  have hx : C.o ∈ M.domain := by
    rw [← C.point y hy]
    exact C.inside _ ⟨le_rfl,C.duration⟩ _ hy
  have hE : M.g C.o (C.E timeAxis) (C.E timeAxis) < 0 := by
    rw [C.ortho,minkowski_eq_mink,mink_time_left]
    exact neg_neg_of_pos one_pos
  have hT : FutureTimelike (M.g C.o) (C.E timeAxis) (T C.o) :=
    ⟨ho.time _ hx,by rw [M.g_symm hx]; exact ht⟩
  have hK : FutureNull (M.g C.o) (C.E timeAxis) (C.E (C.sky y)) :=
    ⟨by rw [C.ortho,C.light _ hy],by
      rw [C.ortho,minkowski_eq_mink,mink_time_left,C.time _ hy]
      exact neg_neg_of_pos one_pos⟩
  rw [C.point _ hy,Launch.K,C.velocity _ hy]
  exact (lorentz_signature M hx).future_pair hE hT hK

/-- The future orientation at the vertex fixes that of the whole
outgoing generator. No choice of a second time orientation at the cut
is needed. -/
theorem launch_future (C : Launch M) (hy : y ∈ C.U)
    (ht : M.g C.o (T C.o) (C.E timeAxis) < 0) (ho : Oriented M T)
    (hs : s ∈ Ioo 0 C.T) :
    M.g (C.σ (s,y)) (T (C.σ (s,y))) (C.K (s,y)) < 0 := by
  let z (u : ℝ) := C.σ (u,y)
  let v (u : ℝ) := C.K (u,y)
  let F (u : ℝ) := M.g (z u) (T (z u)) (v u)
  have hF : ContinuousOn F (Icc 0 s) := by
    intro u hu
    have hu' : u ∈ Ico 0 C.T := ⟨hu.1,hu.2.trans_lt hs.2⟩
    have hx : z u ∈ M.domain := C.inside _ hu' _ hy
    have hz : ContinuousAt z u :=
      (C.diff hu' hy).continuousAt.comp (f := ray y) (ray_deriv y u).continuousAt
    have hv : ContinuousAt v u :=
      (C.D_diff hu' hy radial).continuousAt.comp (f := ray y) (ray_deriv y u).continuousAt
    have hg := (M.regular _ hx).continuousAt.comp hz
    have hT := (ho.cont.continuousAt (M.isOpen.mem_nhds hx)).comp hz
    exact ((hg.clm_apply hT).clm_apply hv).continuousWithinAt
  have h₀ : F 0 < 0 := launch_initial C hy ht ho
  change F s < 0
  by_contra! he
  obtain ⟨u,hu,hu₀⟩ := intermediate_value_Icc hs.1.le hF ⟨h₀.le,he⟩
  rcases hu.1.eq_or_lt with h|h
  · subst u
    exact h₀.ne hu₀
  have hu' : u ∈ Ioo 0 C.T := ⟨h,hu.2.trans_lt hs.2⟩
  have hx := C.inside u (Ioo_subset_Ico_self hu') _ hy
  exact (lorentz_signature M hx).null_pair_ne (ho.time _ hx)
    (C.null hu' hy) (C.K_ne hu' hy) hu₀

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- Locally identify the strictly positive side of an ordinary Lorentz
chart with a physical chart. All inputs here concern open coordinate
sets, scalar derivatives or metric and orientation values. -/
structure MatchedSide (M : Lorentz) (T : Vec → Vec) (x : Vec) where
  i : I
  U : Set R4
  ρ : Vec → ℝ
  openU : IsOpen U
  mem : x ∈ U
  subset : U ⊆ M.domain
  oriented : Oriented M T
  cont : ContinuousOn ρ U
  deriv : DifferentiableAt ℝ ρ x
  positive : 0 < fderiv ℝ ρ x (T x)
  inside : ∀ z ∈ U, 0 < ρ z → z ∈ (A.base i).target ∧
    (A.data i).g z = M.g z ∧ M.g z (T z) ((A.data i).T z) < 0

variable {A} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : V → Vec} {k : V} {a : Fin 2 → V} {p : V}
  (H : MatchedSide A M T (σ p))
  (h : M.CutAt σ k a p)
  (hk : M.g (σ p) (T (σ p)) (D k σ p) < 0)
  (he : H.ρ ∘ σ =ᶠ[𝓝 p] fun _ => 0)

def MatchedSide.cut : A.CutPoint where
  i := H.i
  D := orientedData M T
  U := H.U
  x := σ p
  σ := H.ρ
  screen := adaptScreen h.screen h.positive (H.oriented.time _ h.inside) hk
  openU := H.openU
  mem := H.mem
  regular := fun _ hu => H.oriented.regular (H.subset hu)
  cont := H.cont
  boundary := he.self_of_nhds
  deriv := H.deriv
  outward := conormal_of_level h hk H.deriv h.diff he H.positive
  inside := H.inside

include H h hk he in
theorem MatchedSide.cut_normal :
    (H.cut h hk he).screen.normal = M.normalField σ k a p :=
  adapt_normal h.screen h.positive (H.oriented.time _ h.inside) hk

/-- The chosen parameter s is the actual launch time. No reparameterization
of the marked outgoing velocity or of the partner is made. -/
structure LaunchPatch (A : PhysicalAtlas X P I) (s : ℝ) where
  M : Lorentz
  C : Launch M
  y : Label
  a : Fin 2 → Label
  T : Vec → Vec
  labels : y ∈ C.U
  time : s ∈ Ioo 0 C.T
  positive : 0 < (C.metric a y s).det
  side : A.MatchedSide M T (C.σ (s,y))
  initial : M.g C.o (T C.o) (C.E timeAxis) < 0
  level : side.ρ ∘ C.σ =ᶠ[𝓝 (s,y)] fun _ => 0

namespace LaunchPatch
variable (L : LaunchPatch A s)

theorem future : L.M.g (L.C.σ (s,L.y)) (L.T (L.C.σ (s,L.y))) (L.C.K (s,L.y)) < 0 :=
  launch_future L.C L.labels L.initial L.side.oriented L.time

def point : A.CutPoint :=
  L.side.cut (L.C.cut_at L.time L.labels L.positive) L.future L.level

theorem point_velocity : L.point.screen.L = L.C.K (s,L.y) := rfl

theorem point_normal :
    L.point.screen.normal = L.M.normalField L.C.σ radial (angular ∘ L.a) (s,L.y) :=
  L.side.cut_normal (L.C.cut_at L.time L.labels L.positive) L.future L.level

end LaunchPatch

variable {Dir : Type*} (F : ∀ s : ℝ, 0 < s → Dir → LaunchPatch A s)

def launchCuts : CutFamily A Dir := fun s hs ξ => (F s hs ξ).point

theorem SlabSequence.launch_end [T2Space P] (R : SlabSequence A) :
    CompleteEnd (normalLengths (launchCuts F)) := R.complete_end (launchCuts F)

end PhysicalAtlas
end Vacuum.Global
