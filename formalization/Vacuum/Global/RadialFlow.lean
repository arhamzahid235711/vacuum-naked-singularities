module

public import Vacuum.Global.PhaseScaling

/-!
# Uniform radial geodesic family about the zero section

An affine scaling of a short flow gives a unit-time flow for all
sufficiently small initial velocities, uniformly near the base point.
The extra time margins include both endpoints of every segment.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.CoordinateData

abbrev FanMap := ℝ × Phase → Phase

structure Radial (D : CoordinateData) (F : FanMap) (z : Phase) : Prop where
  initial : F (0,z) = z
  regular : ∀ t ∈ Ioo (-2:ℝ) 2, ContDiffAt ℝ 3 F (t,z)
  symbol : ∀ t ∈ Ioo (-2:ℝ) 2, ContDiffAt ℝ 1 D.Γ (F (t,z)).1
  deriv : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt (fun s => F (s,z)) (D.spray (F (t,z))) t

structure Fan (D : CoordinateData) (p : R4) where
  flow : FanMap
  near : ∀ᶠ z in 𝓝 (p,(0:R4)), D.Radial flow z

variable {D : CoordinateData} {p : R4} {F : FanMap} {z : Phase}

theorem fan_exists (h : ContDiffAt ℝ 3 D.Γ p) : Nonempty (D.Fan p) := by
  have hh : ContDiffAt ℝ (3:ℕ) D.spray (p,0) := by simpa using spray_C3 h 0
  obtain ⟨G,hG⟩ := Paths.smooth_flow hh (by decide)
  have h₀ := hG.initial.self_of_nhds
  have hreg : ∀ᶠ q in 𝓝 ((0:ℝ),(p,(0:R4))),
      ContDiffAt ℝ 3 G q ∧ ContDiffAt ℝ 1 D.Γ (G q).1 ∧
      HasDerivAt (fun t => G (t,q.2)) (D.spray (G q)) q.1 := by
    have ht : Tendsto (fun q => (G q).1) (𝓝 ((0:ℝ),p,(0:R4))) (𝓝 p) := by
      simpa only [h₀] using hG.regular.continuousAt.fst.tendsto
    refine Eventually.and ?_ ((ht.eventually ((h.of_le (show 1 ≤ (3:WithTop ℕ∞) by norm_num)).eventually
      (by norm_num))).and hG.deriv)
    simpa using hG.regular.eventually (by norm_num)
  obtain ⟨A,hA,U,hU,hsub⟩ := mem_nhds_prod_iff.mp hreg
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hA
  let s := ε/2
  have hs : 0 < s := by unfold s; positivity
  let T (q : ℝ × Phase) := ((0:ℝ) + s*q.1,scaleV s⁻¹ q.2)
  let G' := scaleV s ∘ G ∘ T
  have hT : ContDiff ℝ 3 T :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      ((scaleV s⁻¹).contDiff.comp contDiff_snd)
  have hv : Tendsto (scaleV s⁻¹) (𝓝 (p,(0:R4))) (𝓝 (p,(0:R4))) := by
    simpa only [scaleV_apply,smul_zero] using (scaleV s⁻¹).continuous.tendsto (p,0)
  refine ⟨G',?_⟩
  filter_upwards [hv.eventually hG.initial,hv.eventually (eventually_mem_set.mpr hU)] with z hz hu
  have ht (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) : T (t,z) ∈ A ×ˢ U := by
    refine ⟨hb ?_,hu⟩
    simp only [T,zero_add,Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le hs.le).trans (by unfold s; linarith)
  refine ⟨?_,fun t h => ?_,fun t h => (hsub (ht t h)).2.1,fun t h => ?_⟩
  · change scaleV s (G ((0:ℝ)+s*0,scaleV s⁻¹ z)) = z
    rw [mul_zero,add_zero,hz]
    simp [smul_smul,hs.ne']
  · exact (scaleV s).contDiff.contDiffAt.comp _
      ((hsub (ht t h)).1.comp (f := T) _ hT.contDiffAt)
  · exact scale_segment (α := fun u => G (u,scaleV s⁻¹ z)) (r := 0) (s := s)
      (hsub (ht t h)).2.2

theorem Radial.unique (h : D.Radial F z) {α : ℝ → Phase} {S : Set ℝ}
    (hc : IsPreconnected S) (hs : S ⊆ Ioo (-2:ℝ) 2) (hz : 0 ∈ S) (hα : α 0 = z)
    (hd : ∀ t ∈ S, HasDerivAt α (D.spray (α t)) t) {t : ℝ} (ht : t ∈ S) :
    F (t,z) = α t :=
  ode_match (α := fun u => F (u,z)) hc hz (h.initial.trans hα.symm)
    (fun u hu => spray_regular (h.symbol u (hs hu)) _)
    (fun u hu => (h.deriv u (hs hu)).hasDerivWithinAt)
    (fun u hu => (hd u hu).hasDerivWithinAt) ht

theorem Radial.rest {x : R4} (h : D.Radial F (x,0)) {t : ℝ}
    (ht : t ∈ Ioo (-2:ℝ) 2) : F (t,x,0) = (x,0) := by
  apply h.unique (α := fun _ => (x,0)) isPreconnected_Ioo (Subset.refl _)
    (by norm_num) rfl _ ht
  intro u _
  have h₀ : D.spray (x,0) = 0 := by ext <;> simp [spray,acceleration]
  rw [h₀]
  exact hasDerivAt_const u _

end Vacuum.Global.CoordinateData
