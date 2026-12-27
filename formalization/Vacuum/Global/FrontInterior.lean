module

public import Vacuum.Global.FrontMaximum
public import Vacuum.Global.RawCentre

/-!
# A nonflat interior point from the normalized front profile (MS-R2)

Only scalar equicontinuity of the tidal square near the front and
classical convergence off it are needed. An actual smooth point can
be chosen after the nonzero profile is fixed. Its distance from the
front is not required to be uniform in the family.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open Geometry Geometry.Spin

variable {X I Y J B B' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace B']
  (A : Ambient X I)

/-- The scalar comes from a classical interior Lorentz curvature.
The frame may be arbitrary here, since a positive value already
detects nonzero curvature. -/
def InteriorTidal (V : Set X) (s : ℝ) : Prop :=
  ∃ x ∈ V, ∃ i, x ∈ (A.base i).source ∧
    ∃ (M : Lorentz) (E : Tetrad), A.base i x ∈ M.domain ∧
      (A.data i).Γ =ᶠ[𝓝 (A.base i x)] M.Γ ∧ tidalSquare M E (A.base i x) = s

variable {ι W : Type*}

/-- Interior measurements may come from charts that vary with the
transverse parameter. Only the front and interior values must be
measured in compatible normalizations. -/
structure FrontRecovery (V : Set X) (l : Filter ι) (F : ι → SmoothFront) where
  sample : ι → ℝ → ℝ
  value : ℝ → ℝ
  modulus : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ i in l,
    |sample i s - (F i).tidal| < ε
  limit : ∀ᶠ s in 𝓝[>] (0 : ℝ), Tendsto (fun i => sample i s) l (𝓝 (value s))
  classical : ∀ᶠ s in 𝓝[>] (0 : ℝ), A.InteriorTidal V (value s)

/-- At each point one may use a different chart, frame, curve and
choice of smooth approximants. No angular derivatives enter here. -/
structure FrontProfile [TopologicalSpace W] (V : Set X) (l : Filter ι)
    (K : Set W) (q : W → ℝ) where
  compact : IsCompact K
  cont : ContinuousOn q K
  positive : ∃ ω ∈ K, 0 < q ω
  approximants : W → ι → SmoothFront
  trace : ∀ ω ∈ K, FrontLimit l (approximants ω) K q ω
  gap : ∀ ω, ∀ h : ω ∈ K, (trace ω h).gap ≠ 0
  recovery : ∀ ω ∈ K, A.FrontRecovery V l (approximants ω)

/-- Every individual smooth point belongs to some connected open
homogeneous region anchored at the centre. A single such region
need not have compact closure encompassing the entire front. -/
def ScaledPath (V : Set X) (p : ℝ → X) : Prop :=
  ∀ x ∈ V, ∃ U H o, x ∈ U ∧ A.CentreScaling U H o p

variable {A} {N : Ambient Y J} {V : Set X} {l : Filter ι} {F : ι → SmoothFront}
  {a : X → B} {b : Y → B'} {p : ℝ → X} {t₀ : ℝ} {T Ω : X → ℝ}
  {φ : OpenPartialHomeomorph X Y} {K : Set W} {q : W → ℝ}

theorem InteriorTidal.nonflat {s : ℝ} (h : A.InteriorTidal V s) (hs : 0 < s) :
    A.Nonflat V := by
  obtain ⟨x,hx,i,hi,M,E,hm,he,rfl⟩ := h
  by_contra hn
  have hz (u v w : Vec) : M.R (A.base i x) u v w = 0 :=
    by_contra fun hc => hn (nonflat_of_lorentz hx hi hm he hc)
  have hc (u v w z : Spin.Slot) : components M E (A.base i x) u v w z = 0 := by
    simp only [components,Lorentz.rm,hz,map_zero]
    rfl
  simp [tidalSquare,hc] at hs

variable [NeBot l]

theorem FrontRecovery.lower (h : A.FrontRecovery V l F)
    {a b : ℝ} (hab : a < b) (hb : ∀ᶠ i in l, b < (F i).tidal) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), a < h.value s := by
  have hε : 0 < (b-a)/2 := by linarith
  filter_upwards [h.modulus _ hε,h.limit] with s hs hl
  have h' : (a+b)/2 ≤ h.value s := by
    apply ge_of_tendsto hl
    filter_upwards [hs,hb] with i hi hb'
    linarith only [hb',(abs_lt.mp hi).1]
  linarith only [hab,h']

theorem FrontRecovery.nonflat (h : A.FrontRecovery V l F)
    {b : ℝ} (hpos : 0 < b) (hb : ∀ᶠ i in l, b < (F i).tidal) :
    A.Nonflat V := by
  obtain ⟨s,hs,hc⟩ := ((h.lower hpos hb).and h.classical).exists
  exact hc.nonflat hs

variable [TopologicalSpace W]

/-- A positive maximum with nonresonant trace and lapse yields
nonzero curvature at a classical interior point. -/
theorem FrontProfile.nonflat (h : A.FrontProfile V l K q) : A.Nonflat V := by
  obtain ⟨w,hw,hpos⟩ := h.positive
  obtain ⟨ω,hω,hmax⟩ := h.compact.exists_isMaxOn ⟨w,hw⟩ h.cont
  obtain ⟨b,hb,hb'⟩ := (h.trace ω hω).lower_positive hmax
    (hpos.trans_le (hmax hw)) (h.gap ω hω)
  exact (h.recovery ω hω).nonflat hb hb'

/-- **MS-R2–3 with a front test for nonflatness.** Neither nonzero
curvature of the limit nor holonomy is assumed. -/
theorem FrontProfile.maximal [T2Space Y] [SecondCountableTopology Y] [T2Space B']
    (h : A.FrontProfile V l K q) (hp : A.ScaledPath V p)
    (S : A.ScaledRegions a p t₀ T Ω)
    (E : A.IsometricImage N φ) (F' : AttachedMap a b φ) (R : N.DiamondOrder)
    {mark : Set B'} (hpast : N.PastEndpoints b mark) (hcollar : Collared b mark φ.target) :
    Function.Surjective φ := by
  obtain ⟨x,hx,i,hi,hg,hne⟩ := h.nonflat
  obtain ⟨U,H,o,hu,hc⟩ := hp x hx
  exact S.maximal hc ⟨x,hu,i,hi,hg,hne⟩ E F' R hpast hcollar

end Vacuum.Global.Ambient
