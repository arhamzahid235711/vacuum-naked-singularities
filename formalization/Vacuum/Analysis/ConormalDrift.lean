module

public import Vacuum.Analysis.VacuumStrip

/-!
# The differential of the extended conormal drift

The logarithmic time coordinate is included among the derivative
slots. We recover the tangent, normal and time identities from the
choice of extension and the normalizations of the transport.
-/

@[expose] public section
noncomputable section
open Filter Topology InnerProductSpace Set Real

namespace Vacuum.Axial

variable {X : Chart → Chart} {z : Chart}

def angular (r : Chart) := r.2.2

def angularCLM : Chart →L[ℝ] Space :=
  (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ Cylinder)

def spatial (D : Chart →L[ℝ] Chart) : Cylinder →L[ℝ] Cylinder :=
  (ContinuousLinearMap.snd ℝ ℝ Cylinder).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ Cylinder))

structure Extended (X : Chart → Chart) (z : Chart) : Prop where
  unit : ‖angular z‖ = 1
  orthogonal : ∀ᶠ y in 𝓝 z, ⟪angular y,angular (X y)⟫_ℝ = 0
  homogeneous : ∀ᶠ r : ℝ in 𝓝 0,
    X (z + r • (0,0,angular z)) = X z + r • (0,0,angular (X z))

theorem test_line (z v : Chart) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)

theorem along_line (h : DifferentiableAt ℝ X z) (v : Chart) :
    HasDerivAt (fun t : ℝ => X (z + t • v)) (fderiv ℝ X z v) 0 := by
  have he : z + (0:ℝ) • v = z := by simp
  have hh := h
  rw [← he] at hh
  simpa only [he,Function.comp_def] using hh.hasFDerivAt.comp_hasDerivAt _ (test_line z v)

theorem Extended.normal (h : Extended X z) (hd : DifferentiableAt ℝ X z) :
    spatial (fderiv ℝ X z) (0,angular z) = (0,angular (X z)) := by
  have h₁ := along_line hd (0,0,angular z)
  have h₂ := (test_line (X z) (0,0,angular (X z))).congr_of_eventuallyEq h.homogeneous
  exact congrArg Prod.snd (h₁.unique h₂)

theorem Extended.compatible (h : Extended X z) (hd : DifferentiableAt ℝ X z)
    (p : Cylinder) :
    ⟪angular z,(spatial (fderiv ℝ X z) p).2⟫_ℝ + ⟪angular (X z),p.2⟫_ℝ = 0 := by
  have hw := test_line z (0,p)
  have hp := angularCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  have hv := angularCLM.hasFDerivAt.comp_hasDerivAt 0 (along_line hd (0,p))
  have hq := hp.inner ℝ hv
  have ht : Tendsto (fun t : ℝ => z + t • (0,p)) (𝓝 0) (𝓝 z) := by
    simpa using hw.continuousAt.tendsto
  have he := hq.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (ht.eventually h.orthogonal))
  simp only [Function.comp_apply,zero_smul,add_zero] at he
  rw [real_inner_comm p.2]
  exact he

theorem fixed_clock (hd : DifferentiableAt ℝ X z)
    (hx : ∀ᶠ y in 𝓝 z, (X y).1 = 1) (p : Chart) : (fderiv ℝ X z p).1 = 0 := by
  have ht : Tendsto (fun t : ℝ => z + t • p) (𝓝 0) (𝓝 z) := by
    simpa using (test_line z p).continuousAt.tendsto
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ Cylinder).hasFDerivAt.comp_hasDerivAt
    _ (along_line hd p)
  exact h₁.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    (ht.eventually hx))

theorem spatial_bound {D : Chart →L[ℝ] Chart} {K : ℝ}
    (h : ‖D‖ ≤ K) : ‖spatial D‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
  intro v
  apply (norm_snd_le (D (0,v))).trans
  apply (D.le_of_opNorm_le h _).trans
  simp [Prod.norm_def]

theorem clock_error {D : Chart →L[ℝ] Chart} {ν : ℝ}
    (h : ‖(D (1,0)).2‖ ≤ ν) (p : Chart) :
    ‖(D p).2 - spatial D p.2‖ ≤ ν * |p.1| := by
  change ‖(D p).2 - (D (0,p.2)).2‖ ≤ _
  have he : p = p.1 • ((1,0) : Chart) + (0,p.2) := by simp
  rw [congrArg (fun v => (D v).2) he]
  simp only [map_add,map_smul,Prod.snd_add,Prod.smul_snd,add_sub_cancel_right,
    norm_smul,Real.norm_eq_abs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- A pointwise first-jet comparison in the conormal variables. The
reference time derivative vanishes because the axial profile is fixed. -/
structure Near (X : Chart → Chart) (z : Chart) (J : ℝ → Jet) (η : ℝ) : Prop where
  hom : Extended X z
  velocity : ‖-angular (X z) - (J (height (angular z))).velocity (angular z)‖ ≤ η
  time : ‖(fderiv ℝ X z (1,0)).2‖ ≤ η
  linear : ∀ p : Cylinder, ⟪angular z,p.2⟫_ℝ = 0 →
    ‖-angular (fderiv ℝ X z (0,p)) - (J (height (angular z))).variation (angular z) p.2‖ ≤
      η * length p.1 p.2 ∧ |(fderiv ℝ X z (0,p)).2.1| ≤ η * length p.1 p.2

variable {Z : ℝ → Chart} {J : ℝ → Jet}
    {a b H η ν : ℝ} {n : ℕ} {P : ℝ → Jet}

theorem near_band (hn : 1 ≤ n)
    (path : ∀ t ∈ Icc a b, HasDerivAt Z (X (Z t)) t)
    (drift : ∀ t ∈ Icc a b, Commutator.JetBound n X (Z t) H)
    (clock : ∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 (Z t), (X y).1 = 1)
    (near : ∀ t ∈ Icc a b, Near X (Z t) J (min η ν)) :
    Band (angular ∘ Z) (angular ∘ X ∘ Z)
        (fun t => spatial (fderiv ℝ X (Z t)))
        (J ∘ height ∘ angular ∘ Z) a b η ∧
      Variation.Lift (fun t => fderiv ℝ X (Z t)) (fun t => spatial (fderiv ℝ X (Z t)))
        a b H ν := by
  have hd (t) (ht : t ∈ Icc a b) :=
    ((drift t ht).smooth hn).differentiableAt (by simp)
  have hc (t) (ht : t ∈ Icc a b) :
      ContinuousAt (fun r => fderiv ℝ X (Z r)) t := by
    have hs : ContDiffAt ℝ 0 (fderiv ℝ X) (Z t) :=
      ((drift t ht).smooth hn).fderiv_right (by simp)
    exact hs.continuousAt.comp (path t ht).continuousAt
  constructor
  · constructor
    · exact fun t ht => (near t ht).hom.unit
    · exact fun t ht => angularCLM.hasFDerivAt.comp_hasDerivAt t (path t ht)
    · exact fun t ht => (continuousAt_const.clm_comp
        ((hc t ht).clm_comp continuousAt_const)).continuousWithinAt
    · exact fun t ht => (near t ht).hom.normal (hd t ht)
    · exact fun t ht => (near t ht).hom.compatible (hd t ht)
    · exact fun t ht => (near t ht).velocity.trans (min_le_left ..)
    intro t ht p hp
    have hv := (near t ht).linear p hp
    have hl := mul_le_mul_of_nonneg_right (min_le_left η ν) (Real.sqrt_nonneg (p.1^2 + ‖p.2‖^2))
    exact ⟨hv.1.trans hl,hv.2.trans hl⟩
  constructor
  · exact fun t ht => (hc t ht).continuousWithinAt
  · intro t ht
    apply spatial_bound
    simpa only [norm_iteratedFDeriv_one] using (drift t ht).size _ hn
  · exact fun t ht => fixed_clock (hd t ht) (clock t ht)
  exact fun t ht => clock_error ((near t ht).time.trans (min_le_right ..))

end Vacuum.Axial
