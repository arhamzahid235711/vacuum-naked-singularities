module

public import Vacuum.Global.FrontCoordinates
public import Vacuum.Global.FrontWeyl
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The integrated angular balance and the nonflat interior test

Here q is a scalar, the squared norm |S B|²/4 of the prescribed
trace-free deformation at unit scale. D denotes div B and P is the
constant P₀ of the incoming Raychaudhuri equation. The integrated
balance supplies the strictly positive profile.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Vacuum.Global

theorem positive_of_balance {W : Type*} [MeasurableSpace W] {K : Set W}
    {q D : W → ℝ} {P area : ℝ} {μ : Measure W}
    (hmeas : MeasurableSet K) (hP : 0 < P) (ha : 0 < area)
    (hb : (∫ x in K, q x - D x ^ 2 / 2 ∂μ) = 8 * P * area) :
    ∃ x ∈ K, 0 < q x := by
  by_contra! hn
  have hle : ∫ x in K, q x - D x ^ 2 / 2 ∂μ ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := μ) hmeas] with x hx
    change q x - D x ^ 2 / 2 ≤ 0
    linarith only [hn x hx,sq_nonneg (D x)]
  rw [hb] at hle
  exact (not_le_of_gt (by positivity)) hle

namespace Ambient
variable {X I Y J B B' ι W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace W] [MeasurableSpace W]
    (A : Ambient X I)

/-- Signed chart data at unit scale. The transverse modulus belongs
to W₄. The shear jet is tangential. No derivative in the direction of
the exceptional Weyl component enters. -/
structure HomogeneousFront (V : Set X) (l : Filter ι)
    (K : Set W) (q D : W → ℝ) (P : ℝ) where
  compact : IsCompact K
  continuous : ContinuousOn q K
  measure : Measure W
  measurable : MeasurableSet K
  area : ℝ
  area_pos : 0 < area
  amplitude : 0 < P
  balance : (∫ x in K, q x - D x ^ 2 / 2 ∂measure) = 8 * P * area
  small : ∀ x ∈ K, D x + 4*P < 1
  approximants : W → ι → SmoothFront
  jet : ∀ x ∈ K, FaceJet l (approximants x) K q x (D x) P
  recovery : ∀ x ∈ K, A.WeylRecovery V l (approximants x)

namespace HomogeneousFront
variable {A} {N : Ambient Y J} {V : Set X} {l : Filter ι}
    {K : Set W} {q D : W → ℝ} {P : ℝ} (H : A.HomogeneousFront V l K q D P)
    {a : X → B} {b : Y → B'} {p : ℝ → X} {t₀ : ℝ} {T Ω : X → ℝ}
    {φ : OpenPartialHomeomorph X Y}

def profile : A.FrontProfile V l K q where
  compact := H.compact
  cont := H.continuous
  positive := positive_of_balance H.measurable H.amplitude H.area_pos H.balance
  approximants := H.approximants
  trace x hx := (H.jet x hx).trace
  gap x hx := (H.jet x hx).gap (H.small x hx)
  recovery x hx := (H.recovery x hx).front

variable [NeBot l]

include H in
theorem nonflat : A.Nonflat V := H.profile.nonflat

include H in
theorem maximal [T2Space Y] [SecondCountableTopology Y] [T2Space B']
    (hp : A.ScaledPath V p) (S : A.ScaledRegions a p t₀ T Ω)
    (E : A.IsometricImage N φ) (F : AttachedMap a b φ) (R : N.DiamondOrder)
    {mark : Set B'} (hpast : N.PastEndpoints b mark) (hcollar : Collared b mark φ.target) :
    Function.Surjective φ := H.profile.maximal hp S E F R hpast hcollar

end HomogeneousFront
end Ambient
end Vacuum.Global
