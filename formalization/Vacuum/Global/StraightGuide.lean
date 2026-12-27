module

public import Vacuum.Global.DiskForms

/-!
# Straight characteristics across a strict level

The known side is L > L(p). The fixed direction U differentiates
L negatively, so a small negative translation of p lies on that
side. Nearby characteristics have a common affine starting plane.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart

variable {L : R4 → ℝ} {p U : R4}

def line (b U : R4) (t : ℝ) := b + t • U

@[simp] theorem line_zero (b U : R4) : line b U 0 = b := by simp [line]

theorem line_deriv (b U : R4) (t : ℝ) : HasDerivAt (line b U) U t := by
  have h := ((hasDerivAt_id' t).smul_const U).const_add b
  rw [one_smul] at h
  exact h

def transverse (L : R4 → ℝ) (U x : R4) : Prop :=
  ContDiffAt ℝ 3 L x ∧ fderiv ℝ L x U < 0

theorem transverse.near (h : transverse L U p) :
    ∀ᶠ x in 𝓝 p, transverse L U x :=
  (h.1.eventually (by norm_num)).and
    (((h.1.continuousAt_fderiv (by norm_num)).clm_apply (continuousAt_const (y := U))).tendsto.eventually
      (eventually_lt_nhds h.2))

theorem transverse.earlier (h : transverse L U p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), L p < L (p - t • U) := by
  have h₀ : HasFDerivAt L (fderiv ℝ L p) (line p U 0) := by
    rw [line_zero]
    exact (h.1.differentiableAt (by norm_num)).hasFDerivAt
  have hlt := strict_past_side (h₀.comp_hasDerivAt 0 (line_deriv _ _ _)) h.2
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using continuous_neg.tendsto (0:ℝ) :
        Tendsto Neg.neg (𝓝 0) (𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ ht => neg_lt_zero.mpr ht)
  simpa only [Function.comp_apply,line_zero,line,zero_smul,add_zero,neg_smul,sub_eq_add_neg]
    using ht.eventually hlt

theorem line_anti {b : R4} {s : ℝ}
    (h : ∀ t ∈ Icc 0 s, transverse L U (line b U t)) :
    AntitoneOn (L ∘ line b U) (Icc 0 s) := by
  have hd (t) (ht : t ∈ Icc 0 s) :
      HasDerivAt (L ∘ line b U) (fderiv ℝ L (line b U t) U) t :=
    ((h t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ (line_deriv _ _ _)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (h t (interior_subset ht)).2.le)

def slope (L : R4 → ℝ) (U p : R4) : R4 →L[ℝ] ℝ :=
  (fderiv ℝ L p U)⁻¹ • fderiv ℝ L p

theorem transverse.slope_eq (h : transverse L U p) : slope L U p U = 1 :=
  inv_mul_cancel₀ h.2.ne

structure Plane where
  p : R4
  U : R4
  ℓ : R4 →L[ℝ] ℝ
  s : ℝ
  normal : ℓ U = 1

namespace Plane
variable (B : Plane)

def time (x : R4) := B.s + B.ℓ (x - B.p)
def base (x : R4) := x - B.time x • B.U

theorem time_smooth : ContDiff ℝ 3 B.time :=
  contDiff_const.add (B.ℓ.contDiff.comp (contDiff_id.sub contDiff_const))

theorem base_smooth : ContDiff ℝ 3 B.base :=
  contDiff_id.sub (B.time_smooth.smul contDiff_const)

@[simp] theorem time_center : B.time B.p = B.s := by simp [time]
@[simp] theorem base_center : B.base B.p = B.p - B.s • B.U := by simp [base]

@[simp] theorem destination (x : R4) : line (B.base x) B.U (B.time x) = x :=
  sub_add_cancel x _

theorem translated_time (x : R4) (t : ℝ) : B.time (line x B.U t) = B.time x + t := by
  simp [time,line,map_sub,map_add,map_smul,B.normal]
  ring

theorem translated_base (x : R4) (t : ℝ) : B.base (line x B.U t) = B.base x := by
  unfold base
  rw [B.translated_time,add_smul,line]
  abel

end Plane

theorem shrinking_segments {X : Type*} [TopologicalSpace X] {x : X}
    {Q : ℝ × X → Prop} (h : ∀ᶠ q in 𝓝 ((0:ℝ),x), Q q) :
    ∀ᶠ q in 𝓝 ((0:ℝ),x), ∀ t ∈ Icc (0:ℝ) q.1, Q (t,q.2) := by
  obtain ⟨A,hA,B,hB,hi⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨u,v,hh,hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hh.1 hh.2) hB] with q hq t ht
  exact hi (show (t,q.2) ∈ A ×ˢ B from
    ⟨hh' (ordConnected_Ioo.out hh hq.1 ht),hq.2⟩)

end Vacuum.Global.Restart
