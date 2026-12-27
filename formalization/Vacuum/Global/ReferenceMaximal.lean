module

public import Vacuum.Global.CentreObstruction
public import Vacuum.Global.ScaledRegions
public import Vacuum.Global.AdapterCurvature

/-!
# The combined reference nonextension argument (MS-R2–3)

The target is allowed to be a rough Lorentzian extension with compact
causal diamonds and the specified past attachment. No uniqueness of
a geodesic crossing a rough cut, no curvature bound in the extension,
and no field equation in the target are needed.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry

/-- The curvature convention used for nonflatness agrees with the
curvature of the local Lorentz metric. -/
theorem symbolCurvature_oriented (M : Lorentz) (T : R4 → R4) (x u v w : R4) :
    symbolCurvature (orientedData M T).Γ x u v w = M.R x u v w := rfl

namespace Ambient
variable {X I Y J B B' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace B']
  {A : Ambient X I} {N : Ambient Y J} {U : Set X} {H : ℝ → X → X}
  {o x : X} {p : ℝ → X} {i : I} {φ : OpenPartialHomeomorph X Y}
  {a : X → B} {b : Y → B'} {t₀ : ℝ} {T Ω : X → ℝ}

theorem nonflat_of_lorentz {M : Lorentz} {u v w : R4}
    (hx : x ∈ U) (hi : x ∈ (A.base i).source) (hm : A.base i x ∈ M.domain)
    (he : (A.data i).Γ =ᶠ[𝓝 (A.base i x)] M.Γ)
    (hne : M.R (A.base i x) u v w ≠ 0) : A.Nonflat U := by
  refine ⟨x,hx,i,hi,(M.Γ_c1 hm).congr_of_eventuallyEq he,u,v,w,?_⟩
  unfold symbolCurvature
  rw [he.self_of_nhds,he.fderiv_eq]
  exact hne

/-- **MS-R2–3.** The explicit source region and homothety hypotheses
rule out a proper extension in the indicated class. -/
theorem ScaledRegions.maximal [T2Space Y] [SecondCountableTopology Y] [T2Space B']
    (S : A.ScaledRegions a p t₀ T Ω) (C : A.CentreScaling U H o p) (h : A.Nonflat U)
    (E : A.IsometricImage N φ) (F : AttachedMap a b φ) (R : N.DiamondOrder)
    {mark : Set B'} (hpast : N.PastEndpoints b mark) (hcollar : Collared b mark φ.target) :
    Function.Surjective φ :=
  S.regions.surjective E F R (C.no_endpoint E h) hpast hcollar

end Ambient
end Vacuum.Global
