module

public import Vacuum.Global.AdjoinRegion
public import Vacuum.Global.LiftGeodesic

/-!
# A future null geodesic crossing a spacelike level

The ray exists on a two-sided affine interval by Picard–Lindelöf.
Its earlier part lies on the strict past side of the chosen support.
No exponential map or null hypersurface is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem ode_germ_two_sided {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {x : E} (hF : ContDiffAt ℝ 1 F x) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ᶠ t in 𝓝 0, HasDerivAt α (F (α t)) t := by
  obtain ⟨ε,hε,_,r,_,_,_,hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨f,hf,_⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  obtain ⟨h₀,hd⟩ := hf x (Metric.mem_closedBall_self r.coe_nonneg)
  refine ⟨fun t => f (x,t),h₀,?_⟩
  filter_upwards [Ioo_mem_nhds (show 0-ε < 0 by linarith)
    (show 0 < 0+ε by linarith)] with t ht
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem strict_past_side {F : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), F 0 < F t := by
  have hs := hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
  filter_upwards [hs.eventually (eventually_lt_nhds hd),eventually_mem_nhdsWithin] with t h ht
  rw [slope_def_field,sub_zero] at h
  exact sub_pos.mp (by simpa using (div_lt_iff_of_neg ht).mp h)

namespace Ambient
variable {X I : Type*} [TopologicalSpace X] (M : Ambient X I)

def NullAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ∃ i, γ t ∈ (M.base i).source ∧
    (M.data i).null (M.base i (γ t)) (deriv (M.base i ∘ γ) t)

structure Crossing (r : X) (L : X → ℝ) (γ : ℝ → X) (u v : ℝ) : Prop where
  left : u < 0
  right : 0 < v
  center : γ 0 = r
  geodesic : M.OpenGeodesic (Ioo u v) γ
  null : ∀ t ∈ Ioo u v, M.NullAt γ t
  transverse : ∃ d < (0:ℝ), HasDerivAt (L ∘ γ) d 0
  past : ∀ t ∈ Ioo u 0, L r < L (γ t)

variable {M} {r : X} {L : X → ℝ} {i : I}

theorem SymbolsC1.null_segment (hM : M.SymbolsC1) (hr : r ∈ (M.base i).source)
    {w : R4} (hw : (M.data i).null (M.base i r) w) :
    ∃ γ u v, u < (0:ℝ) ∧ 0 < v ∧ γ 0 = r ∧ M.OpenGeodesic (Ioo u v) γ ∧
      HasDerivAt (M.base i ∘ γ) w 0 ∧ ∀ t ∈ Ioo u v, M.NullAt γ t := by
  let D := M.data i
  let e := M.base i
  let p := e r
  have hp : p ∈ e.target := e.map_source hr
  have hD : D.LeviAt p := M.regular _ _ hp
  obtain ⟨α,h₀,hd⟩ := ode_germ_two_sided (CoordinateData.spray_regular (hM _ _ hp) w)
  have hvel := hd.self_of_nhds
  have hL : D.LeviAt (α 0).1 := by rw [h₀]; exact hD
  have htime := CoordinateData.phase_time hL (hvel.hasDerivWithinAt (s := univ))
  have hor : D.g (α 0).1 (D.T (α 0).1) (α 0).2 < 0 := by rw [h₀]; exact hw.2
  have hst : (α 0).1 ∈ e.target := by rw [h₀]; exact hp
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), (α t).1 ∈ e.target ∧
      D.g (α t).1 (D.T (α t).1) (α t).2 < 0 :=
    (hvel.continuousAt.fst.tendsto.eventually (e.open_target.eventually_mem hst)).and
      ((htime.continuousAt univ_mem).tendsto.eventually (eventually_lt_nhds hor))
  obtain ⟨u,v,hz,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.and hd)
  have hi (t : ℝ) (ht : t ∈ Ioo u v) : (α t).1 ∈ e.target := (hh ht).1.1
  let z (t : ℝ) := (α t).1
  let W (t : ℝ) := (α t).2
  let γ := e.symm ∘ z
  have h₁ (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt z (W t) t :=
    (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivAt t (hh ht).2
  have h₂ (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt W (D.acceleration (z t) (W t)) t :=
    (ContinuousLinearMap.snd ℝ R4 R4).hasFDerivAt.comp_hasDerivAt t (hh ht).2
  have hgeo : M.OpenGeodesic (Ioo u v) γ := of_coordinates isOpen_Ioo hi h₁ h₂
  have hphase (t : ℝ) (ht : t ∈ Ioo u v) :
      M.phase i γ t = α t := lift_phase isOpen_Ioo hi h₁ ht
  have hc : γ 0 = r := by
    change e.symm (α 0).1 = r
    rw [h₀]
    exact e.left_inv hr
  refine ⟨γ,u,v,hz.1,hz.2,hc,hgeo,?_,?_⟩
  · have he : deriv (e ∘ γ) 0 = w := congrArg Prod.snd ((hphase _ hz).trans h₀)
    rw [← he]
    exact (hgeo.diff i _ hz (e.map_target (hi _ hz))).hasDerivAt
  intro t ht
  refine ⟨i,e.map_target (hi _ ht),?_⟩
  change D.null (M.phase i γ t).1 (M.phase i γ t).2
  rw [hphase t ht]
  refine ⟨?_,(hh ht).1.2⟩
  have he := constant_of_derivative_zero (S := Ioo u v) isPreconnected_Ioo
    (fun s h => CoordinateData.phase_square (M.regular i _ (hi s h))
      (hh h).2.hasDerivWithinAt) ht hz
  rw [h₀] at he
  exact he.trans hw.1

theorem OpenGeodesic.mono {γ : ℝ → X} {S T : Set ℝ} (h : M.OpenGeodesic S γ)
    (hs : T ⊆ S) : M.OpenGeodesic T γ :=
  ⟨fun _ ht => h.cont _ (hs ht),fun i _ ht => h.diff i _ (hs ht),
    fun i _ ht => h.vel i _ (hs ht)⟩

theorem Support.crossing {V : Set X} (hs : M.Support V r L) (hM : M.SymbolsC1) :
    ∃ γ u v, M.Crossing r L γ u v ∧ MapsTo γ (Ioo u 0) V := by
  obtain ⟨_,⟨i,hi,hL,w,hw,hg⟩,hp⟩ := hs
  let D := M.data i
  let e := M.base i
  have hD : D.LeviAt (e r) := M.regular i _ (e.map_source hi)
  obtain ⟨B,_,hn⟩ := hD.signature.null_basis hD.orient hw
  obtain ⟨γ,u,v,hu,hv,h₀,hgeo,hvel,hnull⟩ := hM.null_segment hi (hn 0)
  let d := D.g (e r) w (B (Pi.single 0 1))
  have hd : d < 0 := hD.signature.future_pair hD.orient hw (hn 0)
  have hcont := hgeo.cont 0 ⟨hu,hv⟩
  have hdiff : DifferentiableAt ℝ (L ∘ e.symm) ((e ∘ γ) 0) := by
    rw [Function.comp_apply,h₀]
    exact hL.differentiableAt (by norm_num)
  have ht : HasDerivAt (L ∘ γ) d 0 := by
    have hder := hdiff.hasFDerivAt.comp_hasDerivAt 0 hvel
    have he : fderiv ℝ (L ∘ e.symm) ((e ∘ γ) 0) (B (Pi.single 0 1)) = d := by
      rw [Function.comp_apply,h₀,hg]
    rw [he] at hder
    apply hder.congr_of_eventuallyEq
    have hr : γ 0 ∈ e.source := by rwa [h₀]
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hr)] with t h
    exact congrArg L (e.left_inv h).symm
  have hlt : ∀ᶠ t in 𝓝[<] (0:ℝ), L r < L (γ t) := by
    simpa only [Function.comp_apply,h₀] using strict_past_side ht hd
  have hprior : ∀ᶠ t in 𝓝 (0:ℝ), L r < L (γ t) → γ t ∈ V :=
    hcont.tendsto.eventually (by rwa [h₀])
  obtain ⟨a,ha,ha'⟩ := (nhdsLT_basis_Ico 0).eventually_iff.mp
    (((hlt.and (hprior.filter_mono nhdsWithin_le_nhds))).and (Ioo_mem_nhdsLT hu))
  have hu' : u < a := (ha' (left_mem_Ico.mpr ha)).2.1
  have hsub : Ioo a v ⊆ Ioo u v := Ioo_subset_Ioo hu'.le le_rfl
  refine ⟨γ,a,v,⟨ha,hv,h₀,hgeo.mono hsub,fun _ h => hnull _ (hsub h),
    ⟨d,hd,ht⟩,fun _ h => (ha' (Ioo_subset_Ico_self h)).1.1⟩,?_⟩
  intro t h
  exact (ha' (Ioo_subset_Ico_self h)).1.2 (ha' (Ioo_subset_Ico_self h)).1.1

end Ambient
end Vacuum.Global
