module

public import Vacuum.Band.Connection
public import Vacuum.Optical.Convergence
public import Mathlib.Algebra.Order.Star.Real

/-!
# Compactified profiles and genuine affine optics

In a fixed orthonormal sky frame the three slots are the physical
metric divided by the squared affine distance, its determinant-one
part, and the area radius divided by the affine distance.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius

-- Use the topological space inherited from the Frobenius norm throughout
-- the calculation of operator norms. Both descriptions are definitionally equal.
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band

open Geometry Optical

abbrev Profile := Screen × Screen × ℝ

def elem (i j : Fin 2) : Screen →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => m i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def adj : Screen →L[ℝ] Screen :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => m.adjugate
    map_add' := by
      intro a b
      ext i j
      simp only [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [add_comm]
    map_smul' := by
      intro r m
      simp [Matrix.adjugate_smul] }

theorem entries {F : ℝ → Screen} {A : Screen} {t : ℝ} (h : HasDerivAt F A t) :
    HasScreenDerivAt F A t :=
  fun i j => (elem i j).hasFDerivAt.comp_hasDerivAt t h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def ray (g : ℝ × X → Profile) (x : X) : Ray where
  G s := s^2 • (g (compact s,x)).1
  C t := (g (t,x)).2.1
  F t := (g (t,x)).2.2

def project (P : Jet X Profile) : CutJet :=
  let d := P.2.2 (1,0)
  (P.1.1,(P.2.1.2.2,d.2.2),P.2.1.2.1,d.2.1)

def screenDerivative (D : (ℝ × X) →L[ℝ] Profile) := (D (1,0)).2.1

def radialSecond (H : Hess X Profile) := (H (1,0) (1,0)).2.1

def opticalShear (P : Jet X Profile) :=
  ((1-P.1.1)^2) • (project P).shearField

theorem project_smooth : ContDiff ℝ 1 (project (X := X)) := by
  unfold project
  fun_prop

theorem opticalShear_smooth : ContDiff ℝ 1 (opticalShear (X := X)) := by
  have h := project_smooth (X := X)
  have ha : ContDiff ℝ 1 (fun p : Jet X Profile => (project p).2.2.1.adjugate) :=
    adj.contDiff.comp h.snd.snd.fst
  exact ((contDiff_const.sub contDiff_fst.fst).pow 2).smul
    ((contDiff_const (c := (1/2:ℝ))).smul (ha.mul h.snd.snd.snd))


variable {g : ℝ × X → Profile} {t s : ℝ} {x : X}

theorem ray_derivatives (hg : DifferentiableAt ℝ g (t,x)) :
    HasScreenDerivAt (ray g x).C (screenDerivative (fderiv ℝ g (t,x))) t ∧
    HasDerivAt (ray g x).F ((fderiv ℝ g (t,x) (1,0)).2.2) t := by
  have hd := hg.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hh := (ContinuousLinearMap.snd ℝ Screen (Screen × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  exact ⟨entries ((ContinuousLinearMap.fst ℝ Screen ℝ).hasFDerivAt.comp_hasDerivAt t hh),
    (ContinuousLinearMap.snd ℝ Screen ℝ).hasFDerivAt.comp_hasDerivAt t hh⟩

theorem project_eq (hg : DifferentiableAt ℝ g (t,x)) :
    (ray g x).jet t = project (lift g (t,x)) := by
  unfold Ray.jet
  rw [(ray_derivatives hg).1.sdiff_eq,(ray_derivatives hg).2.deriv]
  rfl

theorem ray_second (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ g (u,x))
    (hd : DifferentiableAt ℝ (fderiv ℝ g) (t,x)) :
    HasScreenDerivAt (sdiff (ray g x).C) (radialSecond (hessian g (t,x))) t := by
  have ht := hd.hasFDerivAt.comp_hasDerivAt (l := fderiv ℝ g) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have ha := (ContinuousLinearMap.apply ℝ Profile ((1:ℝ),(0:X))).hasFDerivAt.comp_hasDerivAt t ht
  have hh := (ContinuousLinearMap.snd ℝ Screen (Screen × ℝ)).hasFDerivAt.comp_hasDerivAt t ha
  refine (entries ((ContinuousLinearMap.fst ℝ Screen ℝ).hasFDerivAt.comp_hasDerivAt t hh)).congr ?_
  exact hg.mono fun _ h => (ray_derivatives h).1.sdiff_eq


/-- Positive definite determinant-one part and its area factor, in
a fixed sky basis. No differential constraint is included here. -/
structure Normalized (K : Set X) (g : ℝ × X → Profile) : Prop where
  positive : ∀ z ∈ cylinder K, 0 < (g z).2.2
  definite : ∀ z ∈ cylinder K, (g z).2.1.PosDef
  det : ∀ z ∈ cylinder K, (g z).2.1.det = 1
  metric : ∀ z ∈ cylinder K, (g z).1 = (g z).2.2 ^ 2 • (g z).2.1

variable {K : Set X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Normalized.metric_eq (h : Normalized K g) (hx : x ∈ K) (hs : 0 < s) :
    (ray g x).G s = (s * (ray g x).F (compact s)) ^ 2 • (ray g x).C (compact s) := by
  change s ^ 2 • (g (compact s,x)).1 = _
  rw [h.metric _ ⟨Ioo_subset_Icc_self (compact_mem hs),hx⟩,smul_smul,mul_pow]
  rfl

theorem Normalized.factor (h : Normalized K g) (hx : x ∈ K) (hs : 0 < s) :
    area ((ray g x).G s) = s * (ray g x).F (compact s) := by
  have hz : (compact s,x) ∈ cylinder K := ⟨Ioo_subset_Icc_self (compact_mem hs),hx⟩
  have he : ((ray g x).C (compact s)).det = 1 := h.det _ hz
  have hf : 0 < (ray g x).F (compact s) := h.positive _ hz
  rw [area,h.metric_eq hx hs,Matrix.det_smul,he,mul_one,Fintype.card_fin,
    Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem Normalized.shape (h : Normalized K g) (hx : x ∈ K) (hs : 0 < s) :
    conformal ((ray g x).G s) = (ray g x).C (compact s) := by
  have hf : 0 < (ray g x).F (compact s) :=
    h.positive _ ⟨Ioo_subset_Icc_self (compact_mem hs),hx⟩
  rw [conformal,h.factor hx hs,h.metric_eq hx hs,inv_smul_smul₀ (by positivity)]

theorem Normalized.metric_pos (h : Normalized K g) (hx : x ∈ K) (hs : 0 < s) :
    ((ray g x).G s).PosDef := by
  have hz : (compact s,x) ∈ cylinder K := ⟨Ioo_subset_Icc_self (compact_mem hs),hx⟩
  have hf : 0 < (ray g x).F (compact s) := h.positive _ hz
  rw [h.metric_eq hx hs]
  exact (h.definite _ hz).smul (by positivity)

end Vacuum.Band
