module

public import Vacuum.Global.GeodesicUnique

/-!
# First order uniqueness for an isometry in charts

Follow the map and its derivative along a straight line in the source
chart. The source Christoffel symbols are parameters of the equation.
Lipschitz continuity in the unknowns follows from C¹ symbols only on
the target side.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace Vacuum.Global.IsometryJet

abbrev First := R4 × (R4 →L[ℝ] R4)
abbrev Params := Symbol4 × R4

def first (f : R4 → R4) (x : R4) : First := (f x,fderiv ℝ f x)

def field (D : CoordinateData) (p : Params × First) : First :=
  (p.2.2 p.1.2, p.2.2.comp (p.1.1 p.1.2) -
    (D.Γ p.2.1 (p.2.2 p.1.2)).comp p.2.2)

variable {A D : CoordinateData} {f g : R4 → R4} {x : R4}

theorem first_continuous (h : IsometryJet A D f x) : ContinuousAt (first f) x :=
  h.deriv.continuousAt.prodMk h.J_deriv.continuousAt

theorem field_regular {p : Params × First} (h : ContDiffAt ℝ 1 D.Γ p.2.1) :
    ContDiffAt ℝ 1 (field D) p := by
  have hJ : ContDiffAt ℝ 1 (fun z : Params × First => z.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  have hΓ : ContDiffAt ℝ 1 (fun z : Params × First => z.1.1) p :=
    contDiffAt_fst.comp p contDiffAt_fst
  have hv : ContDiffAt ℝ 1 (fun z : Params × First => z.1.2) p :=
    contDiffAt_snd.comp p contDiffAt_fst
  have hD : ContDiffAt ℝ 1 (fun z : Params × First => D.Γ z.2.1) p :=
    h.comp p (contDiffAt_fst.comp p contDiffAt_snd)
  exact (hJ.clm_apply hv).prodMk ((hJ.clm_comp (hΓ.clm_apply hv)).sub
    ((hD.clm_apply (hJ.clm_apply hv)).clm_comp hJ))

theorem first_velocity {σ : ℝ → R4} {t : ℝ} {v : R4}
    (h : IsometryJet A D f (σ t)) (hd : HasDerivAt σ v t) :
    HasDerivAt (first f ∘ σ) (field D ((A.Γ (σ t),v),first f (σ t))) t := by
  have he : fderiv ℝ (fderiv ℝ f) (σ t) v =
      (field D ((A.Γ (σ t),v),first f (σ t))).2 := by
    apply ContinuousLinearMap.ext
    intro u
    exact eq_sub_of_add_eq (h.connection v u)
  have hJ := h.J_deriv.comp_hasDerivAt t hd
  rw [he] at hJ
  exact (h.deriv.comp_hasDerivAt t hd).prodMk hJ

theorem first_along_segment {σ : ℝ → R4} {v : R4} {K : ℝ≥0} {V : Set (Params × First)}
    (hK : LipschitzOnWith K (field D) V)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt σ v t)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, IsometryJet A D f (σ t) ∧
      ((A.Γ (σ t),v),first f (σ t)) ∈ V)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, IsometryJet A D g (σ t) ∧
      ((A.Γ (σ t),v),first g (σ t)) ∈ V)
    (h₀ : first f (σ 0) = first g (σ 0)) : first f (σ 1) = first g (σ 1) := by
  let a (t : ℝ) := (A.Γ (σ t),v)
  let s (t : ℝ) := {z | (a t,z) ∈ V}
  let F (t : ℝ) (z : First) := field D (a t,z)
  have hl (t : ℝ) : LipschitzOnWith K (F t) (s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have h := hK.dist_le_mul (a t,p) hp (a t,q) hq
    rw [Prod.dist_eq (x := (a t,p)) (y := (a t,q))] at h
    simpa [F] using h
  have hdf (t) (ht : t ∈ Icc (0:ℝ) 1) := (hf t ht).1.first_velocity (hd t ht)
  have hdg (t) (ht : t ∈ Icc (0:ℝ) 1) := (hg t ht).1.first_velocity (hd t ht)
  exact ODE_solution_unique_of_mem_Icc_right (f := first f ∘ σ) (g := first g ∘ σ)
    (a := 0) (b := 1) (fun t _ => hl t)
    (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).2)
    (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).2) h₀ (right_mem_Icc.mpr zero_le_one)

/-- At a common point an isometric germ is uniquely determined by
its value and first derivative. -/
theorem germ_eq (hf : ∀ᶠ y in 𝓝 x, IsometryJet A D f y)
    (hg : ∀ᶠ y in 𝓝 x, IsometryJet A D g y)
    (hD : ContDiffAt ℝ 1 D.Γ (f x)) (he : first f x = first g x) :
    f =ᶠ[𝓝 x] g := by
  let p : Params × First := ((A.Γ x,0), first f x)
  obtain ⟨K,V,hV,hK⟩ := (field_regular (p := p) hD).exists_lipschitzOnWith
  have ht {F : R4 → R4} (h : ∀ᶠ y in 𝓝 x, IsometryJet A D F y)
      (heq : first f x = first F x) :
      ∀ᶠ z in 𝓝 (x,(0:R4)), IsometryJet A D F z.1 ∧ ((A.Γ z.1,z.2),first F z.1) ∈ V := by
    have hfst := continuousAt_fst (p := (x,(0:R4)))
    have hc : ContinuousAt (fun z : R4 × R4 => ((A.Γ z.1,z.2), first F z.1)) (x,0) :=
      ((h.self_of_nhds.src.symbol.comp (g := A.Γ) hfst).prodMk continuousAt_snd).prodMk
        (h.self_of_nhds.first_continuous.comp (g := first F) hfst)
    exact (hfst.tendsto.eventually h).and (hc.preimage_mem_nhds (by
      change V ∈ 𝓝 ((A.Γ x,0),first F x)
      rw [← heq]
      exact hV))
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff_ball.mp ((ht hf rfl).and (ht hg he))
  filter_upwards [ball_mem_nhds x hε] with y hy
  let σ (t : ℝ) := x + t • (y - x)
  have hσ : σ 0 = x := by simp [σ]
  have hσ' : σ 1 = y := by simp [σ]
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (σ t,y - x) ∈ ball (x,(0:R4)) ε := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((convex_ball x ε).add_smul_sub_mem (mem_ball_self hε) hy ht)
      (by simpa only [dist_zero_right,← dist_eq_norm] using mem_ball.mp hy)
  have hd (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt σ (y-x) t := by
    simpa [σ] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have hu := first_along_segment (f := f) (g := g) (A := A) hK hd
    (fun t ht => (hs _ (hseg t ht)).1) (fun t ht => (hs _ (hseg t ht)).2)
    (by rw [hσ]; exact he)
  rw [hσ'] at hu
  exact congrArg Prod.fst hu

end Vacuum.Global.IsometryJet
