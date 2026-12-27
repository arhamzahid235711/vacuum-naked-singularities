module

public import Vacuum.Optical.Triangle

/-!
# Separation and the metric on marked cuts

Two extensions of the compactified profiles that give the same physical
metric at every positive affine distance represent one datum. The sky
is fixed. No quotient by reparametrizations of it is taken.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry
variable {D : Type*} {q r v : D → Ray}

def Same (q r : D → Ray) : Prop := ∀ ξ, EqOn (q ξ).G (r ξ).G (Ioi 0)

theorem Same.shear (h : Same q r) (ξ : D) {s : ℝ} (hs : 0 < s) :
    cutShear (q ξ).G s = cutShear (r ξ).G s := by
  have he : (q ξ).G =ᶠ[𝓝 s] (r ξ).G :=
    (lt_mem_nhds hs).mono fun _ ht => h ξ ht
  have hd : sdiff (conformal ∘ (q ξ).G) s = sdiff (conformal ∘ (r ξ).G) s := by
    ext i j
    exact ((he.fun_comp conformal).fun_comp (fun M : Screen => M i j)).deriv_eq
  rw [cutShear,cutShear,hd,he.self_of_nhds]

theorem finite_separates (a : Finite q r) (he : distance q r = 0) : Same q r := by
  have le₁ : 0 ≤ ⨆ p, discrepancy q r p := Real.iSup_nonneg fun _ => norm_nonneg _
  have le₂ : 0 ≤ ⨆ p, speedError q r p := Real.iSup_nonneg fun _ => abs_nonneg _
  have le₃ : 0 ≤ ⨆ p, shearError q r p := Real.iSup_nonneg fun _ => Real.sqrt_nonneg _
  unfold distance at he
  intro ξ s hs
  have hs' : 0 < s := hs
  have hp : metricError q r (ξ,⟨s,hs'.le⟩) ≤ 0 :=
    (le_ciSup a.metric _).trans (by linarith only [he,le₁,le₂,le₃])
  simp only [metricError,Ray.normalized,ite_eq_right hs'.ne'] at hp
  have hh := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hp (norm_nonneg _)))
  have hk := congrArg (fun M : Screen => (s^2) • M) hh
  simpa only [smul_inv_smul₀ (by positivity : s^2 ≠ 0)] using hk

theorem vertex_value {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : EqOn f g (Ioo 0 1)) : f 0 = g 0 := by
  have ht : Tendsto (fun u => u) (𝓝[>] (0:ℝ)) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with u hu hu' using Ioo_subset_Icc_self ⟨hu,hu'⟩
  have he : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with u hu hu' using h ⟨hu,hu'⟩
  exact tendsto_nhds_unique (((hf 0 (by simp)).tendsto.comp ht).congr' he)
    ((hg 0 (by simp)).tendsto.comp ht)


variable [TopologicalSpace D]

theorem Same.vertex (h : Same q r) (a : Family q) (b : Family r) (ξ : D) :
    (q ξ).C 0 = (r ξ).C 0 ∧ (q ξ).F 0 = (r ξ).F 0 := by
  refine ⟨vertex_value (a.cont ξ).snd.snd.fst (b.cont ξ).snd.snd.fst ?_,
    vertex_value (a.cont ξ).snd.fst.fst (b.cont ξ).snd.fst.fst ?_⟩
  · intro u hu
    have hs := affine_pos hu
    have hv := (a.regular ξ).shape _ hs
    rw [compact_affine hu,h ξ hs,(b.regular ξ).shape _ hs,compact_affine hu] at hv
    exact hv.symm
  · intro u hu
    have hs := affine_pos hu
    have hv := (a.regular ξ).factor _ hs
    rw [compact_affine hu,h ξ hs,(b.regular ξ).factor _ hs,compact_affine hu] at hv
    exact (mul_left_cancel₀ hs.ne' hv).symm

theorem Same.physical (h : Same q r) (a : Family q) (b : Family r) (p : Domain D) :
    discrepancy q r p = 0 ∧ metricError q r p = 0 ∧ speedError q r p = 0 := by
  rcases p with ⟨ξ,s,hs⟩
  change 0 ≤ s at hs
  have hv := h.vertex a b ξ
  simp only [discrepancy,metricError,speedError,Ray.cut,Ray.normalized,Ray.velocity,hv.1,hv.2]
  rcases hs.eq_or_lt with he|ht
  · subst s; simp
  have he : (q ξ).G =ᶠ[𝓝 s] (r ξ).G :=
    (lt_mem_nhds ht).mono fun _ hu => h ξ hu
  simp only [he.self_of_nhds,(he.fun_comp area).deriv_eq,sub_self,norm_zero,abs_zero,and_self]

omit [TopologicalSpace D] in
theorem Same.energy (h : Same q r) (ξ : D) : shearError q r ξ = 0 := by
  have hh : (q ξ).energy (r ξ) =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp [Ray.energy,h.shear ξ hs]
  rw [shearError,integral_congr_ae hh,integral_zero,Real.sqrt_zero]

variable [Nonempty D]

theorem Same.zero (h : Same q r) (a : Family q) (b : Family r) : distance q r = 0 := by
  unfold distance
  simp_rw [fun p => (h.physical a b p).1,fun p => (h.physical a b p).2.1,
    fun p => (h.physical a b p).2.2,h.energy,iSup_const]
  norm_num

variable [CompactSpace D]

theorem distance_eq_zero (a : Family q) (b : Family r) :
    distance q r = 0 ↔ Same q r :=
  ⟨finite_separates (a.finite b),fun h => h.zero a b⟩


theorem distance_congr {w : D → Ray}
    (a : Family q) (b : Family r) (c : Family v) (d : Family w)
    (h : Same q v) (k : Same r w) : distance q r = distance v w := by
  have h₁ := h.zero a c
  have h₂ := k.zero b d
  have h₃ : distance v q = 0 := by rw [distance_symm,h₁]
  have h₄ : distance w r = 0 := by rw [distance_symm,h₂]
  apply le_antisymm
  · have t := distance_triangle (a.finite c) (c.finite b) (a.finite b)
    have u := distance_triangle (c.finite d) (d.finite b) (c.finite b)
    linarith only [h₁,h₄,t,u]
  · have t := distance_triangle (c.finite a) (a.finite d) (c.finite d)
    have u := distance_triangle (a.finite b) (b.finite d) (a.finite d)
    linarith only [h₂,h₃,t,u]

/-- Ambient space for the marked metric. Membership here alone does not
imply vacuum realizability or the existence of a regular vertex. -/
structure Data (D : Type*) [TopologicalSpace D] where
  cuts : D → Ioi (0:ℝ) → Screen
  profile : ∃ q : D → Ray, Family q ∧ ∀ ξ (s : Ioi (0:ℝ)), (q ξ).G s = cuts ξ s

namespace Data

def mark (q : D → Ray) (a : Family q) : Data D :=
  ⟨fun ξ s => (q ξ).G s, q, a, fun _ _ => rfl⟩

def rep (x : Data D) : D → Ray := x.profile.choose

omit [Nonempty D] [CompactSpace D] in
theorem valid (x : Data D) : Family x.rep := x.profile.choose_spec.1

omit [Nonempty D] [CompactSpace D] in
theorem represents (x : Data D) (ξ : D) (s : Ioi (0:ℝ)) :
    (x.rep ξ).G s = x.cuts ξ s := x.profile.choose_spec.2 ξ s

omit [Nonempty D] [CompactSpace D] in
theorem eq_of_same {x y : Data D} (h : Same x.rep y.rep) : x = y := by
  have he : x.cuts = y.cuts := by
    funext ξ s
    rw [← represents,← represents]
    exact h ξ s.property
  cases x; cases y
  congr

instance : MetricSpace (Data D) where
  dist x y := distance x.rep y.rep
  dist_self x := (distance_eq_zero x.valid x.valid).mpr (fun _ _ _ => rfl)
  dist_comm x y := distance_symm x.rep y.rep
  dist_triangle x y z :=
    distance_triangle (x.valid.finite y.valid) (y.valid.finite z.valid) (x.valid.finite z.valid)
  eq_of_dist_eq_zero := fun {x y} h => eq_of_same ((distance_eq_zero x.valid y.valid).mp h)

theorem dist_mark (a : Family q) (b : Family r) : dist (mark q a) (mark r b) = distance q r :=
  distance_congr (mark q a).valid (mark r b).valid a b
    (fun ξ s hs => represents (mark q a) ξ ⟨s,hs⟩)
    (fun ξ s hs => represents (mark r b) ξ ⟨s,hs⟩)

end Data
end Vacuum.Optical
