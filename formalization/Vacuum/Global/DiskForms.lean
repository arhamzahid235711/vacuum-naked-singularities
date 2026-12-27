module

public import Vacuum.Global.SecondForm

/-!
# Geometric Cauchy data on the actual support disk

The regular comparison gives identical normalizations and two
fundamental forms on every sufficiently small local subparameterization.
This use of null completeness precedes spacelike PDE uniqueness.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {M : Ambient X I} {N : Ambient Y J} {A : PhysicalAtlas Y P J}
  {i : I} {j : J} {r : X} {L : X → ℝ} {V : Set X} {f : X → Y} {H : R4 → R4}

theorem CoordinateData.normal_of_level {D : CoordinateData} {F : B → R4} {a : B}
    {ℓ : R4 → ℝ} {c : ℝ} (h : D.RegularAt (F a)) (hL : DifferentiableAt ℝ ℓ (F a))
    (hf : DifferentiableAt ℝ F a) (hc : ∀ᶠ x in 𝓝 a, ℓ (F x) = c)
    (ht : D.timelike (F a) (D.dualLevel ℓ (F a))) :
    D.UnitNormal F a (D.normalized (F a) (D.dualLevel ℓ (F a))) := by
  obtain ⟨hT,hN⟩ := unit_normal ht
  refine ⟨hT,hN,fun u => unit_orthogonal h ℓ _ ?_⟩
  have he : ℓ ∘ F =ᶠ[𝓝 a] fun _ => c := hc
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp a hL hf,fderiv_const_apply] at hd
  exact DFunLike.congr_fun hd u

namespace Ambient.PastBridge

theorem normals (h : M.PastBridge i N j V f r L H) :
    ∀ᶠ x in 𝓝 (M.base i r),
      (M.data i).timelike x ((M.data i).dualLevel (L ∘ (M.base i).symm) x) := by
  obtain ⟨u,hu,he⟩ := h.normal
  exact (M.regular i _ ((M.base i).map_source h.src)).toRegularAt.timelike_near h.level hu he

theorem forms (h : M.PastBridge i N j V f r L H) (hf : M.LocalMapOn N f V) :
    ∀ᶠ x in 𝓝 (M.base i r), ∀ (F : B → R4) (a : B), F a = x → ContDiffAt ℝ 2 F a →
      (∀ᶠ y in 𝓝 a, L ((M.base i).symm (F y)) = L r) →
      ∃ n, (M.data i).UnitNormal F a n ∧
        (N.data j).UnitNormal (H ∘ F) a (fderiv ℝ H (F a) n) ∧
        ∀ u v, (M.data i).firstForm F a u v = (N.data j).firstForm (H ∘ F) a u v ∧
          (M.data i).secondForm F n a u v =
            (N.data j).secondForm (H ∘ F) (fderiv ℝ H (F a) n) a u v := by
  filter_upwards [h.disk hf,h.normals,h.level.eventually (by norm_num)] with x hx hn hl F a he hF hv
  subst x
  have hj := hx hv.self_of_nhds
  have hN := CoordinateData.normal_of_level hj.src.toRegularAt
    (hl.differentiableAt (by norm_num)) (hF.differentiableAt (by norm_num)) hv hn
  exact ⟨_,hN,hj.forms hF hN⟩

end Ambient.PastBridge

theorem PhysicalAtlas.NC.disk [T2Space P] (hNC : A.NC)
    (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (h : M.Support V r L) (ho : IsOpen V) (hf : M.LocalMapOn A.ambient f V) :
    ∃ i j, ∃ (e : OpenPartialHomeomorph R4 R4), M.PastBridge i A.ambient j V f r L e ∧
      M.base i r ∈ e.source ∧ ContDiffAt ℝ 3 e.symm (e (M.base i r)) ∧
      ∀ᶠ x in 𝓝 (M.base i r), (L ∘ (M.base i).symm) x = L r →
        BoundaryJet (M.data i) (A.data j) e x := by
  obtain ⟨i,j,H,hH⟩ := hNC.bridge hM hA h ho hf
  obtain ⟨e,he,hEq,hR⟩ := hH.local_diffeomorphism hf
  subst H
  exact ⟨i,j,e,hH,he,hR,hH.disk hf⟩

end Vacuum.Global
