module

public import Vacuum.Global.LevelNormal

/-!
# Agreement of the first and second fundamental forms

For any local parameterization in the support disk the connection
identity identifies the ambient covariant Hessians. Pairing them
against the corresponding future unit normals gives the same sign
and value of the second fundamental form.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace CoordinateData

def along (D : CoordinateData) (F : B → R4) (a u v : B) :=
  fderiv ℝ (fderiv ℝ F) a u v + D.Γ (F a) (fderiv ℝ F a u) (fderiv ℝ F a v)

def firstForm (D : CoordinateData) (F : B → R4) (a u v : B) :=
  D.g (F a) (fderiv ℝ F a u) (fderiv ℝ F a v)

def secondForm (D : CoordinateData) (F : B → R4) (N : R4) (a u v : B) :=
  -D.g (F a) N (D.along F a u v)

def UnitNormal (D : CoordinateData) (F : B → R4) (a : B) (N : R4) : Prop :=
  D.timelike (F a) N ∧ D.g (F a) N N = -1 ∧ ∀ u, D.g (F a) N (fderiv ℝ F a u) = 0

end CoordinateData

variable {D E : CoordinateData} {H : R4 → R4} {F : B → R4} {a : B}

theorem hessian_comp (hf : ContDiffAt ℝ 2 F a) (hh : ContDiffAt ℝ 2 H (F a)) (u v : B) :
    fderiv ℝ (fderiv ℝ (H ∘ F)) a u v =
      fderiv ℝ H (F a) (fderiv ℝ (fderiv ℝ F) a u v) +
      fderiv ℝ (fderiv ℝ H) (F a) (fderiv ℝ F a u) (fderiv ℝ F a v) := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := hd.clm_apply (hasFDerivAt_const v a)
  have h₂ := (((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp a (hf.differentiableAt (by norm_num)).hasFDerivAt)
  have h₃ := h₂.clm_apply h₁
  have h₄ := ((((hh.comp a hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v a))
  have he : (fun x => fderiv ℝ (H ∘ F) x v) =ᶠ[𝓝 a]
      fun x => fderiv ℝ H (F x) (fderiv ℝ F x v) := by
    filter_upwards [hf.eventually (by norm_num),
      hf.continuousAt.tendsto.eventually (hh.eventually (by norm_num))] with x hx hy
    rw [fderiv_comp x (hy.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num))]
    rfl
  have h₅ := h₄.unique (h₃.congr_of_eventuallyEq he)
  simpa using DFunLike.congr_fun h₅ u

namespace BoundaryJet
variable (h : BoundaryJet D E H (F a)) (hf : ContDiffAt ℝ 2 F a)
include h hf

theorem along (u v : B) :
    E.along (H ∘ F) a u v = fderiv ℝ H (F a) (D.along F a u v) := by
  rw [CoordinateData.along,hessian_comp hf h.reg,
    fderiv_comp a (h.reg.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,add_assoc,Function.comp_apply,
    h.connection,CoordinateData.along,map_add]

theorem forms {N : R4} (hn : D.UnitNormal F a N) :
    E.UnitNormal (H ∘ F) a (fderiv ℝ H (F a) N) ∧
    ∀ u v, D.firstForm F a u v = E.firstForm (H ∘ F) a u v ∧
      D.secondForm F N a u v = E.secondForm (H ∘ F) (fderiv ℝ H (F a) N) a u v := by
  have hd := fderiv_comp a (h.reg.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num))
  refine ⟨⟨h.timelike hn.1,(h.metric _ _).symm.trans hn.2.1,fun u => ?_⟩,fun u v => ⟨?_,?_⟩⟩
  · rw [hd,ContinuousLinearMap.comp_apply]
    exact (h.metric _ _).symm.trans (hn.2.2 u)
  · rw [CoordinateData.firstForm,CoordinateData.firstForm,hd]
    exact h.metric _ _
  · rw [CoordinateData.secondForm,CoordinateData.secondForm,h.along hf]
    exact congrArg Neg.neg (h.metric _ _)

end BoundaryJet
end Vacuum.Global
