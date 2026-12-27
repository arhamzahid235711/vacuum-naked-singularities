module

public import Vacuum.Global.TransportBuild

/-!
# Uniqueness of transported data and the candidate isometry

Both the true differential and the independently transported matrix
are retained. Their equality beyond the common side is not assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart

theorem transport_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p U : R4} {L : R4 → ℝ} {f : R4 × E → E} {u v : R4 → E}
    (hL : transverse L U p) (hf : ContDiffAt ℝ 1 f (p,u p))
    (hu : ∀ᶠ x in 𝓝 p, solves U f u x) (hv : ∀ᶠ x in 𝓝 p, solves U f v x)
    (he : ∀ᶠ x in 𝓝 p, L p < L x → u x = v x) :
    u =ᶠ[𝓝 p] v := by
  have hr : ContDiffAt ℝ 1 (field U f) (p,u p) := contDiffAt_const.prodMk hf
  have ht : Tendsto (fun y => (y,u y)) (𝓝 p) (𝓝 (p,u p)) :=
    continuousAt_id.prodMk hu.self_of_nhds.1.continuousAt
  have hh := ht.eventually (hr.eventually (by norm_num))
  have hd := characteristic_tube (U := U) (hu.and (hv.and (hh.and he)))
  obtain ⟨B,hB,hp⟩ := choose_plane hL hd
  subst U
  filter_upwards [hp] with x hx
  obtain ⟨hs,hside,hb⟩ := hx
  let a := line (B.base x) B.U
  have h₀ : u (a 0) = v (a 0) := (hb 0 (left_mem_Icc.mpr hs.le)).2.2.2 (by
    rw [line_zero]; exact hside)
  have h := ode_match (F := field B.U f) (α := fun t => (a t,u (a t)))
    (β := fun t => (a t,v (a t))) isPreconnected_Icc (left_mem_Icc.mpr hs.le)
    (Prod.ext rfl h₀) (fun t h => (hb t h).2.2.1)
    (fun t h => (hb t h).1.along.hasDerivWithinAt)
    (fun t h => (hb t h).2.1.along.hasDerivWithinAt)
  have heq : u (a (B.time x)) = v (a (B.time x)) := congrArg Prod.snd
    (h (right_mem_Icc.mpr hs.le))
  rwa [show a (B.time x) = x from B.destination _] at heq

open IsometryJet

abbrev Matrix4 := R4 →L[ℝ] R4

def rhs (D E : CoordinateData) (U : R4) (z : R4 × First) :=
  IsometryJet.field E ((D.Γ z.1,U),z.2)

variable {D E : CoordinateData} {p U : R4} {L : R4 → ℝ} {H : R4 → R4}

theorem rhs_regular (U : R4) {q : First}
    (hD : ContDiffAt ℝ 2 D.Γ p) (hE : ContDiffAt ℝ 2 E.Γ q.1) :
    ContDiffAt ℝ 2 (rhs D E U) (p,q) := by
  have hJ : ContDiffAt ℝ 2 (fun z : R4 × First => z.2.2) (p,q) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hΓ : ContDiffAt ℝ 2 (fun z : R4 × First => D.Γ z.1) (p,q) :=
    hD.comp _ contDiffAt_fst
  have hΓ' : ContDiffAt ℝ 2 (fun z : R4 × First => E.Γ z.2.1) (p,q) :=
    hE.comp (f := fun z : R4 × First => z.2.1) (p,q) contDiffAt_snd.fst
  have hu := contDiffAt_const (c := U) (x := (p,q)) (𝕜 := ℝ) (n := 2)
  exact (hJ.clm_apply hu).prodMk ((hJ.clm_comp (hΓ.clm_apply hu)).sub
    ((hΓ'.clm_apply (hJ.clm_apply hu)).clm_comp hJ))

theorem first_solves (U : R4) (h : IsometryJet D E H p) :
    solves U (rhs D E U) (first H) p := by
  have hd : DifferentiableAt ℝ (first H) p := h.deriv.differentiableAt.prodMk
    h.J_deriv.differentiableAt
  have h₀ : HasFDerivAt (first H) (fderiv ℝ (first H) p) (line p U 0) := by
    rw [line_zero]; exact hd.hasFDerivAt
  have hj : IsometryJet D E H (line p U 0) := by rw [line_zero]; exact h
  have hh := (h₀.comp_hasDerivAt _ (line_deriv _ _ _)).unique
    (hj.first_velocity (line_deriv _ _ _))
  rw [line_zero] at hh
  exact ⟨hd,hh⟩

structure Guide (D E : CoordinateData) (L : R4 → ℝ) (U p : R4) (H Φ : R4 → R4)
    (J : R4 → Matrix4) : Prop where
  pos : ContDiffAt ℝ 2 Φ p
  vel : ContDiffAt ℝ 2 J p
  center : Φ p = H p
  linear : J p = fderiv ℝ H p
  eqn : ∀ᶠ x in 𝓝 p, solves U (rhs D E U) (fun y => (Φ y,J y)) x
  side : ∀ᶠ x in 𝓝 p, L p < L x → Φ x = H x ∧ J x = fderiv ℝ H x

theorem guide (hL : transverse L U p) (hH : ContDiffAt ℝ 3 H p)
    (hD : ContDiffAt ℝ 2 D.Γ p) (hE : ContDiffAt ℝ 2 E.Γ (H p))
    (hh : ∀ᶠ x in 𝓝 p, L p < L x → IsometryJet D E H x) :
    ∃ Φ J, Guide D E L U p H Φ J := by
  have hg : ContDiffAt ℝ 2 (first H) p :=
    (hH.of_le (by norm_num)).prodMk (hH.fderiv_right (by norm_num))
  obtain ⟨u,hu,he,hsol⟩ := transport hL (rhs_regular (q := first H p) U hD hE) hg
    (hh.mono fun _ h => fun hx => first_solves _ (h hx))
  refine ⟨fun x => (u x).1,fun x => (u x).2,hu.fst,hu.snd,congrArg Prod.fst he,
    congrArg Prod.snd he,hsol.mono fun _ h => h.1,?_⟩
  filter_upwards [hsol] with x hx h
  exact ⟨congrArg Prod.fst (hx.2 h),congrArg Prod.snd (hx.2 h)⟩

end Vacuum.Global.Restart
