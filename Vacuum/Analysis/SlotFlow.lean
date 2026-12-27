module

public import Vacuum.Analysis.AxialGrowth
public import Vacuum.Analysis.Variation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The differential acting on the derivative slots

Extend the angular velocity homogeneously of degree one in the
ambient spatial variable. The scalar (logarithmic radius) velocity
is homogeneous of degree zero there. A normal displacement then
remains a normal displacement with constant coefficient. The other
components satisfy the tangent variational equation on the cylinder.
-/

@[expose] public section
noncomputable section
open Set Real InnerProductSpace

namespace Vacuum.Axial

abbrev Cylinder := ℝ × Space

def project (y v : Space) : Space := v - ⟪y,v⟫_ℝ • y

theorem projected {y : Space} (hy : ‖y‖ = 1) (v : Space) : Tangent y (project y v) := by
  constructor
  · rw [hy,one_pow]
  simp [project,inner_sub_right,real_inner_smul_right,hy]

theorem project_length {y : Space} (hy : ‖y‖ = 1) (v : Space) :
    ‖project y v‖ ≤ ‖v‖ := by
  have h : ‖project y v‖^2 = ‖v‖^2 - ⟪y,v⟫_ℝ^2 := by
    unfold project
    rw [norm_sub_sq_real,norm_smul,hy,Real.norm_eq_abs,mul_one,sq_abs,
      real_inner_smul_right,real_inner_comm y v]
    ring
  nlinarith [norm_nonneg v,sq_nonneg ⟪y,v⟫_ℝ]

theorem decomposition_bounds {y : Space} (hy : ‖y‖ = 1) (p : Cylinder) :
    |⟪y,p.2⟫_ℝ| ≤ ‖p‖ ∧
    length p.1 (project y p.2) ≤ 2 * ‖p‖ ∧
    ‖p‖ ≤ length p.1 (project y p.2) + |⟪y,p.2⟫_ℝ| := by
  have h₁ : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h₂ := (project_length hy p.2).trans (norm_snd_le p)
  refine ⟨(product_bound hy.le (norm_snd_le p)).trans_eq (one_mul _),?_,?_⟩
  · have hsq := length_sq p.1 (project y p.2)
    nlinarith [sq_abs p.1,abs_nonneg p.1,norm_nonneg p,norm_nonneg (project y p.2)]
  · obtain ⟨hra,hva⟩ := length_bounds p.1 (project y p.2)
    rw [Prod.norm_def]
    refine max_le (hra.trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
    have h := norm_le_norm_sub_add p.2 (⟪y,p.2⟫_ℝ • y)
    rw [norm_smul,hy,mul_one] at h
    exact h.trans (add_le_add hva le_rfl)

/-- The chart equation here runs in increasing log v. The two small
errors compare the negative velocity and its derivative to the forward
axial field. The radial and compatibility identities are exact. -/
structure Band (Y U : ℝ → Space) (A : ℝ → Cylinder →L[ℝ] Cylinder)
    (P : ℝ → Jet) (a b η : ℝ) : Prop where
  unit : ∀ t ∈ Icc a b, ‖Y t‖ = 1
  velocity : ∀ t ∈ Icc a b, HasDerivAt Y (U t) t
  continuous : ContinuousOn A (Icc a b)
  normal : ∀ t ∈ Icc a b, A t (0,Y t) = (0,U t)
  compatible : ∀ t ∈ Icc a b, ∀ p, ⟪Y t,(A t p).2⟫_ℝ + ⟪U t,p.2⟫_ℝ = 0
  close : ∀ t ∈ Icc a b, ‖-U t - (P t).velocity (Y t)‖ ≤ η
  linear : ∀ t ∈ Icc a b, ∀ p : Cylinder, ⟪Y t,p.2⟫_ℝ = 0 →
    ‖-(A t p).2 - (P t).variation (Y t) p.2‖ ≤ η * length p.1 p.2 ∧
    |(A t p).1| ≤ η * length p.1 p.2

variable {Y U : ℝ → Space} {A : ℝ → Cylinder →L[ℝ] Cylinder}
  {P : ℝ → Jet} {a b η : ℝ} {W : ℝ → Cylinder}

theorem Band.normal_derivative {t : ℝ} (h : Band Y U A P a b η)
    (ht : t ∈ Icc a b) (hw : HasDerivAt W (A t (W t)) t) :
    HasDerivAt (fun s => ⟪Y s,(W s).2⟫_ℝ) 0 t := by
  have hw' : HasDerivAt (fun s => (W s).2) (A t (W t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt t hw
  have d := (h.velocity t ht).inner ℝ hw'
  rw [h.compatible t ht] at d
  exact d

theorem Band.conserved (h : Band Y U A P a b η) (hab : a ≤ b)
    (hw : ∀ t ∈ Icc a b, HasDerivAt W (A t (W t)) t) :
    ⟪Y a,(W a).2⟫_ℝ = ⟪Y b,(W b).2⟫_ℝ := by
  let f := fun s => ⟪Y s,(W s).2⟫_ℝ
  have hd (t) (ht : t ∈ Icc a b) := h.normal_derivative ht (hw t ht)
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hd' (t) (ht : t ∈ interior (Icc a b)) :=
    (hd t (interior_subset ht)).hasDerivWithinAt (s := interior (Icc a b))
  exact le_antisymm
    (monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Icc ..)
      hc hd' (fun _ _ => le_rfl) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    (antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ => 0) (convex_Icc ..)
      hc hd' (fun _ _ => le_rfl) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)

def tangentPart (y : Space) (p : Cylinder) : Cylinder := (p.1,project y p.2)

theorem Band.tangent_derivative {t : ℝ} (h : Band Y U A P a b η) (ht : t ∈ Icc a b)
    (hw : HasDerivAt W (A t (W t)) t) :
    HasDerivAt (fun s => tangentPart (Y s) (W s)) (A t (tangentPart (Y t) (W t))) t := by
  have h0 : HasDerivAt (fun s => (0,Y s) : ℝ → Cylinder) (0,U t) t :=
    (hasDerivAt_const t (0:ℝ)).prodMk (h.velocity t ht)
  have hd := hw.fun_sub ((h.normal_derivative ht hw).fun_smul h0)
  rw [zero_smul,add_zero] at hd
  have he (y : Space) (p : Cylinder) :
      tangentPart y p = p - ⟪y,p.2⟫_ℝ • (0,y) := by
    ext1 <;> simp [tangentPart,project]
  simp only [he,map_sub,map_smul,h.normal t ht]
  exact hd

theorem Band.reverse (h : Band Y U A P a b η)
    (hw : ∀ t ∈ Icc a b, HasDerivAt W (A t (W t)) t) :
    Segment (fun s => Y (b-s)) (fun s => project (Y (b-s)) (W (b-s)).2)
      (fun s => (W (b-s)).1) (fun s => P (b-s)) 0 (b-a) η := by
  have back (s : ℝ) (hs : s ∈ Icc 0 (b-a)) : b-s ∈ Icc a b :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  constructor
  · exact fun s hs => projected (h.unit _ (back s hs)) _
  intro s hs
  have ht := back s hs
  let t := b-s
  let p := tangentPart (Y t) (W t)
  have hv := h.linear t ht p (projected (h.unit _ ht) _).orth
  refine ⟨_,_, - (A t p).1,?_,?_,?_,h.close t ht,hv.1,by rw [abs_neg]; exact hv.2⟩
  · rw [add_sub_cancel]
    have d := (h.velocity t ht).scomp s ((hasDerivAt_id' s).const_sub b)
    rw [neg_smul,one_smul] at d
    exact d
  · change HasDerivAt _ ((P t).variation (Y t) p.2 + (-(A t p).2 - (P t).variation (Y t) p.2)) _
    rw [add_sub_cancel]
    have d := (h.tangent_derivative ht (hw t ht)).scomp s ((hasDerivAt_id' s).const_sub b)
    rw [neg_smul,one_smul] at d
    exact (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s d
  · have d := (h.tangent_derivative ht (hw t ht)).scomp s ((hasDerivAt_id' s).const_sub b)
    rw [neg_smul,one_smul] at d
    exact (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s d

variable {L Λ z δ : ℝ}

theorem Band.restrict {c d : ℝ} (h : Band Y U A P a b η) (hs : Icc c d ⊆ Icc a b) :
    Band Y U A P c d η :=
  ⟨fun t ht => h.unit t (hs ht),fun t ht => h.velocity t (hs ht),
    h.continuous.mono hs,fun t ht => h.normal t (hs ht),
    fun t ht => h.compatible t (hs ht),fun t ht => h.close t (hs ht),
    fun t ht => h.linear t (hs ht)⟩

theorem Band.norm_bound (h : Band Y U A P a b η) (hab : a ≤ b)
    (hw : ∀ t ∈ Icc a b, HasDerivAt W (A t (W t)) t)
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hδ : 0 < δ)
    (hj : ∀ t ∈ Icc a b, Admissible (P t) δ L Λ z (height (Y t)))
    (small : η ≤ tolerance L Λ δ) :
    ‖W a‖ ≤ 3 * prefactor L Λ * exp (4*δ*(b-a)) * ‖W b‖ := by
  have hh := (h.reverse hw).distortion (sub_nonneg.mpr hab) hL hΛ hz hδ
    (fun s hs => hj (b-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) small
  simp only [sub_zero,sub_sub_cancel] at hh
  have h₁ := (decomposition_bounds (h.unit a (left_mem_Icc.mpr hab)) (W a)).2.2
  obtain ⟨h₂,h₃,_⟩ := decomposition_bounds (h.unit b (right_mem_Icc.mpr hab)) (W b)
  rw [h.conserved hab hw] at h₁
  have hg : 1 ≤ prefactor L Λ * exp (4*δ*(b-a)) :=
    one_le_mul_of_one_le_of_one_le (prefactor_ge hL hΛ)
      (one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hab)))
  have hk := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ _ from le_trans zero_le_one hg)
  linarith only [hh,h₁,h₂,hk,mul_le_mul_of_nonneg_right hg (norm_nonneg (W b))]

theorem Band.propagator {T : ℝ} (h : Band Y U A P a b η) (hab : a ≤ b) (ht : b-a ≤ T)
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hδ : 0 < δ)
    (hj : ∀ t ∈ Icc a b, Admissible (P t) δ L Λ z (height (Y t)))
    (small : η ≤ tolerance L Λ δ) :
    Angular.Propagator A a b (3 * prefactor L Λ * exp (4*δ*T))
      (3 * prefactor L Λ * exp (4*δ*T)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image h.continuous.norm
  intro p
  have hb : ∀ t ∈ Icc a b, ‖A t‖ ≤ max K 1 :=
    fun t ht' => (hK (mem_image_of_mem _ ht')).trans (le_max_left ..)
  obtain ⟨X,hx,hX⟩ := Variation.variational hab h.continuous (lt_max_of_lt_right zero_lt_one) hb p
  have aux (t : ℝ) (hmem : t ∈ Icc a b) :
      ‖X t‖ ≤ 3 * prefactor L Λ * exp (4*δ*T) * ‖p‖ := by
    have sub := Icc_subset_Icc_left (b := b) hmem.1
    have e := (h.restrict sub).norm_bound hmem.2 (fun s hs => hX s (sub hs))
      hL hΛ hz hδ (fun s hs => hj s (sub hs)) small
    rw [hx] at e
    have hc := prefactor_ge hL hΛ
    apply e.trans
    gcongr
    linarith [hmem.1]
  exact ⟨X,hx,aux a (left_mem_Icc.mpr hab),fun t hm => ⟨hX t hm,aux t hm⟩⟩

/-- The constant is chosen before the length of the band, all actual
velocity errors, the jet and its forcing bound. The number of spatial
derivatives n may be fixed arbitrarily before fixing the axial profile. -/
theorem all_slots {n : ℕ} {κ : ℝ}
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hδ : 0 < δ)
    (hgap : (n:ℝ)*(4*δ) < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ), j ≤ n →
    ∀ (Y U : ℝ → Space) (A : ℝ → Cylinder →L[ℝ] Cylinder) (P : ℝ → Jet) (a b M : ℝ)
      (Q : ℝ → Angular.Tensor j Cylinder), a ≤ b → 0 ≤ M →
      Band Y U A P a b (tolerance L Λ δ) →
      (∀ t ∈ Icc a b, Admissible (P t) δ L Λ z (height (Y t))) →
      Angular.Equation Q A a b κ M →
      ‖Q b‖ ≤ C^j * ‖Q a‖ + 2*(M*C^j/κ) := by
  have hc : 1 ≤ 3 * prefactor L Λ / 2 := by linarith [prefactor_ge hL hΛ]
  have hk : 0 < κ := lt_of_le_of_lt (by positivity) hgap
  obtain ⟨T,hT,hcon⟩ := Angular.choose_length hc (by positivity) hgap
  rw [show 2 * (3 * prefactor L Λ / 2) = 3 * prefactor L Λ by ring] at hcon
  let C := 3 * prefactor L Λ * exp (4*δ*T)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_exp_iff.mpr (by positivity))
  refine ⟨C,hC,fun j hj Y U A P a b M Q hab hM h hP hQ => ?_⟩
  have hc' : 0 ≤ C := le_trans zero_le_one hC
  refine Angular.iterate hab hk hM hc' hc' hT (hcon j hj).le hQ ?_
  intro x y hx hxy hy ht
  rw [ite_self]
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  exact (h.restrict sub).propagator hxy ht hL hΛ hz hδ (fun t hm => hP t (sub hm)) le_rfl

end Vacuum.Axial
