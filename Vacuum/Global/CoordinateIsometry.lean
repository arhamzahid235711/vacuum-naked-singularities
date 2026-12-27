module

public import Vacuum.Global.NullLaunch
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# An isometric chart change preserves the geodesic equation

A comparison is specified by C² coordinate maps, metric equality and
time orientation. The connection identity is deduced by differentiating
metric equality, using the torsion-free and metric-compatible conditions
on the two coordinate symbols. No regularity of second derivatives of
the ambient metric is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem Lorentzian.nondegenerate {g : Bilinear4} (hg : Lorentzian g)
    {u : R4} (hu : ∀ y, g u y = 0) : u = 0 := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨x,rfl⟩ := A.surjective u
  have h : ∀ y, mink x y = 0 := fun y => (hA x y).symm.trans (hu (A y))
  have hx : x = 0 := by
    ext i
    fin_cases i
    · simpa [mink, Pi.single_apply] using h (Pi.single 0 1)
    · simpa [mink, Pi.single_apply] using h (Pi.single 1 1)
    · simpa [mink, Pi.single_apply] using h (Pi.single 2 1)
    · simpa [mink, Pi.single_apply] using h (Pi.single 3 1)
  rw [hx, map_zero]

theorem Lorentzian.future_pair {g : Bilinear4} {T u v : R4} (hg : Lorentzian g)
    (hT : g T T < 0) (hu : FutureTimelike g T u) (hv : FutureNull g T v) :
    g u v < 0 := by
  obtain ⟨A,k,hk,ht,hA⟩ := hg.adapt hT
  obtain ⟨x,rfl⟩ := A.surjective u
  obtain ⟨y,rfl⟩ := A.surjective v
  obtain ⟨hxx,hx⟩ := hu
  obtain ⟨hyy,hy⟩ := hv
  rw [← ht, hA, mink_time_left] at hx hy
  rw [hA] at hxx hyy ⊢
  exact mul_neg_of_pos_of_neg hk (mink_strict_pair (neg_of_mul_neg_right hxx hk.le)
    (nonpos_of_mul_nonpos_right hyy.le hk) (neg_neg_iff_pos.mp (neg_of_mul_neg_right hx hk.le))
    (neg_neg_iff_pos.mp (neg_of_mul_neg_right hy hk.le)))

namespace CoordinateData
variable (D : CoordinateData)

/-- A Levi-Civita symbol in the given coordinates. The equation is the
coordinate form of metric compatibility for constant vector fields. -/
structure LeviAt (p : R4) : Prop extends D.RegularAt p where
  deriv : DifferentiableAt ℝ D.g p
  symm : ∀ x y, D.Γ p x y = D.Γ p y x
  compat : ∀ h x y, fderiv ℝ D.g p h x y =
    D.g p (D.Γ p h x) y + D.g p x (D.Γ p h y)

variable {D}
end CoordinateData

/-- A local metric equality in oriented coordinates. This is pointwise
data together with an equality on an unspecified open germ. -/
structure IsometryJet (A D : CoordinateData) (Φ : R4 → R4) (x : R4) : Prop where
  src : A.LeviAt x
  tgt : D.LeviAt (Φ x)
  reg : ContDiffAt ℝ 2 Φ x
  metric : ∀ᶠ y in 𝓝 x, ∀ u v,
    A.g y u v = D.g (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v)
  future : D.g (Φ x) (D.T (Φ x)) (fderiv ℝ Φ x (A.T x)) < 0

namespace IsometryJet
variable {A D : CoordinateData} {Φ : R4 → R4} {x : R4} (h : IsometryJet A D Φ x)

include h

theorem metric_at (u v : R4) :
    A.g x u v = D.g (Φ x) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) :=
  h.metric.self_of_nhds u v

theorem invertible : (fderiv ℝ Φ x).IsInvertible := by
  let J := fderiv ℝ Φ x
  have hi : Function.Injective J := by
    intro u v he
    apply sub_eq_zero.mp
    apply h.src.signature.nondegenerate
    intro y
    rw [h.metric_at]
    change D.g (Φ x) (J (u - v)) (J y) = 0
    rw [map_sub, he, sub_self, map_zero]
    rfl
  have hs := LinearMap.surjective_of_injective (f := J.toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv, rfl⟩

theorem null_pull {v : R4} (hv : D.null (Φ x) (fderiv ℝ Φ x v)) :
    A.null x v := by
  have ht : D.timelike (Φ x) (fderiv ℝ Φ x (A.T x)) :=
    ⟨by rw [← h.metric_at]; exact h.src.orient, h.future⟩
  exact ⟨(h.metric_at _ _).trans hv.1, (h.metric_at _ _).trans_lt
    (h.tgt.signature.future_pair h.tgt.orient ht hv)⟩

theorem J_deriv : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
  ((h.reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

theorem deriv : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
  (h.reg.differentiableAt (by norm_num)).hasFDerivAt

theorem Hess_symm (u v : R4) :
    fderiv ℝ (fderiv ℝ Φ) x u v = fderiv ℝ (fderiv ℝ Φ) x v u :=
  (h.reg.isSymmSndFDerivAt (by simp)).eq u v

/-- The derivative of the pullback metric. -/
theorem metric_diff (w u v : R4) :
    fderiv ℝ A.g x w u v =
      D.g (Φ x) (fderiv ℝ Φ x u) (fderiv ℝ (fderiv ℝ Φ) x w v) +
      (D.g (Φ x) (fderiv ℝ (fderiv ℝ Φ) x w u) (fderiv ℝ Φ x v) +
        fderiv ℝ D.g (Φ x) (fderiv ℝ Φ x w) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v)) := by
  have hl := (h.src.deriv.hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have hu := h.J_deriv.clm_apply (hasFDerivAt_const u x)
  have hv := h.J_deriv.clm_apply (hasFDerivAt_const v x)
  have hr := (((h.tgt.deriv.hasFDerivAt.comp x h.deriv).clm_apply hu).clm_apply hv)
  have he := hl.unique (hr.congr_of_eventuallyEq (h.metric.mono fun _ hy => hy u v))
  simpa using congrArg (fun f : R4 →L[ℝ] ℝ => f w) he

/-- Defect of the change-of-connection law before proving that it vanishes. -/
def deficit (A D : CoordinateData) (Φ : R4 → R4) (x w u : R4) :=
    fderiv ℝ (fderiv ℝ Φ) x w u + D.Γ (Φ x) (fderiv ℝ Φ x w) (fderiv ℝ Φ x u)
      - fderiv ℝ Φ x (A.Γ x w u)

theorem deficit_symm (u v : R4) :
    deficit A D Φ x u v = deficit A D Φ x v u := by
  unfold deficit
  rw [h.Hess_symm u v, h.tgt.symm (fderiv ℝ Φ x u), h.src.symm u v]

theorem deficit_skew (w u v : R4) :
    D.g (Φ x) (deficit A D Φ x w u) (fderiv ℝ Φ x v) +
    D.g (Φ x) (deficit A D Φ x w v) (fderiv ℝ Φ x u) = 0 := by
  have hd := h.metric_diff w u v
  rw [h.src.compat, h.tgt.compat, h.metric_at, h.metric_at] at hd
  rw [h.tgt.signature.symm (deficit A D Φ x w v)]
  simp [deficit]
  linarith only [hd]

/-- The pullback of the two connections agrees. -/
theorem connection (w u : R4) :
    fderiv ℝ (fderiv ℝ Φ) x w u + D.Γ (Φ x) (fderiv ℝ Φ x w) (fderiv ℝ Φ x u) =
      fderiv ℝ Φ x (A.Γ x w u) := by
  apply sub_eq_zero.mp
  change deficit A D Φ x w u = 0
  apply h.tgt.signature.nondegenerate
  intro y
  obtain ⟨v,rfl⟩ := h.invertible.bijective.2 y
  have h₂ := h.deficit_skew u v w
  have h₃ := h.deficit_skew v w u
  rw [h.deficit_symm u w] at h₂
  rw [h.deficit_symm v w, h.deficit_symm v u] at h₃
  linarith only [h.deficit_skew w u v, h₂, h₃]

/-- Transformation of the second-order equation including one-sided
initial times. -/
theorem geodesic {z v : ℝ → R4} {t : ℝ} {S : Set ℝ}
    (hz : z t = x) (hd : HasDerivWithinAt z (v t) S t)
    (ha : HasDerivWithinAt v (A.acceleration x (v t)) S t) :
    HasDerivWithinAt (Φ ∘ z) (fderiv ℝ Φ x (v t)) S t ∧
    HasDerivWithinAt (fun s => fderiv ℝ Φ (z s) (v s))
      (D.acceleration (Φ x) (fderiv ℝ Φ x (v t))) S t := by
  subst x
  refine ⟨h.deriv.comp_hasDerivWithinAt t hd, ?_⟩
  have hc := (h.J_deriv.comp_hasDerivWithinAt t hd).clm_apply ha
  unfold CoordinateData.acceleration at *
  simp only [Function.comp_apply, map_neg, ← h.connection (v t) (v t), neg_add_rev] at hc
  convert hc using 1
  abel

end IsometryJet
end Vacuum.Global
