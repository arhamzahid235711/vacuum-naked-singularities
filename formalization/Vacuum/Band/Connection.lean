module

public import Vacuum.Band.Corrected

/-!
# Hessians in a fixed product connection

In an angular chart a time-dependent tensor is an E-valued function.
The domain and tensor bundle can have different connection matrices.
We take the bundle slot first in ω, so ω(z)(e)(v) differentiates a
constant section e in direction v. All formulae use the genuine
two-variable differential.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory

namespace Vacuum.Band

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Connection (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Γ : (ℝ × X) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] (ℝ × X)
  ω : (ℝ × X) → E →L[ℝ] (ℝ × X) →L[ℝ] E
  base : Continuous Γ
  section_reg : ContDiff ℝ 1 ω

namespace Connection

variable (C : Connection X E)

def nabla (f : ℝ × X → E) (z : ℝ × X) := fderiv ℝ f z + C.ω z (f z)

def term (P : Jet X E) := P.2.2 + C.ω P.1 P.2.1

def correction (P : Jet X E) : Hess X E :=
  (C.ω P.1).comp P.2.2 + (fderiv ℝ C.ω P.1).flip P.2.1 +
  ((C.ω P.1).comp (C.term P)).flip -
  ((ContinuousLinearMap.compL ℝ (ℝ × X) (ℝ × X) E) (C.term P)).comp (C.Γ P.1)

def second (f : ℝ × X → E) := corrected C.correction f

/-- Agreement at every classical point with the iterated covariant derivative
in a frame, including the connection on the covariant differentiation slot. -/
theorem second_eq {f : ℝ × X → E} {z : ℝ × X}
    (hf : DifferentiableAt ℝ f z) (hd : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v w : ℝ × X) :
    C.second f z v w = fderiv ℝ (C.nabla f) z v w +
      C.ω z (C.nabla f z w) v - C.nabla f z (C.Γ z v w) := by
  have ht := hd.hasFDerivAt.fun_add
    (((C.section_reg.differentiable (by simp)) z).hasFDerivAt.clm_apply hf.hasFDerivAt)
  unfold nabla
  rw [ht.fderiv]
  let a := hessian f z v w
  let b := C.ω z (fderiv ℝ f z v) w
  let q := fderiv ℝ C.ω z v (f z) w
  let r := C.ω z (C.nabla f z w) v
  let s := C.nabla f z (C.Γ z v w)
  change a + (b + q + r - s) = (a + (b + q)) + r - s
  abel


theorem correction_cont [FiniteDimensional ℝ X] : Continuous C.correction := by
  refine continuous_clm_apply.mpr fun v => continuous_clm_apply.mpr fun w => ?_
  have hω : Continuous (fun p : Jet X E => C.ω p.1) :=
    C.section_reg.continuous.comp continuous_fst
  have ht : Continuous C.term :=
    continuous_snd.snd.add (hω.clm_apply continuous_snd.fst)
  have hD := ((C.section_reg.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).comp (continuous_fst (Y := E × ((ℝ × X) →L[ℝ] E)))
  have hΓ := ((C.base.clm_apply (continuous_const (y := v))).clm_apply
    (continuous_const (y := w))).comp (continuous_fst (Y := E × ((ℝ × X) →L[ℝ] E)))
  have hdv : Continuous (fun p : Jet X E => p.2.2 v) :=
    continuous_snd.snd.clm_apply continuous_const
  exact ((((hω.clm_apply hdv).clm_apply continuous_const).add
    ((hD.clm_apply continuous_snd.fst).clm_apply continuous_const)).add
    ((hω.clm_apply (ht.clm_apply continuous_const)).clm_apply continuous_const)).sub
    (ht.clm_apply hΓ)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} {K : Set X} {A L σ p : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {g : ℝ × X → E} {G : ι → ℝ × X → E}

theorem convergence [NeBot l] {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]
    (h : TwoJets l K A L σ d c G g)
    (hp : 1 ≤ p) (hσ : 0 < 1 - p * (1 - σ)) :
    StrongLp l (chart ν K) p (fun i => C.second (G i)) (C.second g) ∧
    MovingCut.RayLimit l (Icc 0 1) p
      (fun i (x : ↥K) t => C.second (G i) (t,x.val))
      (fun (x : ↥K) t => C.second g (t,x.val)) :=
  ⟨h.corrected_joint C.correction_cont hp hσ,h.corrected_rays C.correction_cont hp hσ⟩

end Connection
end Vacuum.Band
