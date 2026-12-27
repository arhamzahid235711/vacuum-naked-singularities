module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Tactic.Linarith

/-!
# Smooth superposition on continuous paths

A C^k function on an open neighborhood of the range of a continuous
path induces a C^k map on the Banach space of paths. No global bounds
are required on the function or its derivatives.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Paths

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Classical in
def lift (f : E → F) (u : C(K,E)) : C(K,F) :=
  if h : Continuous (f ∘ u) then ⟨_,h⟩ else 0

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem lift_apply {f : E → F} {u : C(K,E)} (h : ∀ t, ContinuousAt f (u t)) (s : K) :
    lift f u s = f (u s) := by
  have hc : Continuous (f ∘ u) := continuous_iff_continuousAt.mpr fun t =>
    (h t).comp u.continuous.continuousAt
  unfold lift
  rw [dite_eq_left hc]
  rfl

variable (K E F) in
def pointwise : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) :=
  let B : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
    { toFun := fun D => {
        toFun := fun u => ⟨fun t => D t (u t),D.continuous.clm_apply u.continuous⟩
        map_add' := fun a b => ContinuousMap.ext fun t => map_add (D t) _ _
        map_smul' := fun c a => ContinuousMap.ext fun t => map_smul (D t) _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) B 1 fun D u => by
    rw [one_mul]
    apply (ContinuousMap.norm_le (B D u) (mul_nonneg (norm_nonneg D) (norm_nonneg u))).mpr
    intro t
    exact ((D t).le_opNorm (u t)).trans
      (mul_le_mul (D.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

theorem pointwise_apply (D : C(K,E →L[ℝ] F)) (u : C(K,E)) (t : K) :
    pointwise K E F D u t = D t (u t) := rfl

omit [NormedSpace ℝ E] in
theorem tube {P : E → Prop} {u : C(K,E)} (h : ∀ t, ∀ᶠ x in 𝓝 (u t), P x) :
    ∀ᶠ v in 𝓝 u, ∀ t, P (v t) := by
  have hv : Continuous (fun z : C(K,E) × K => z.1 z.2) := continuous_eval
  have he : ∀ᶠ v in 𝓝 u, ∀ t ∈ (univ : Set K), P (v t) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    exact fun t _ => (hv.continuousAt (x := (u,t))).tendsto.eventually (h t)
  exact he.mono fun _ h' t => h' t (mem_univ t)


theorem regular_near {f : E → F} {u : C(K,E)} {k : ℕ}
    (h : ∀ t, ContDiffAt ℝ k f (u t)) :
    ∀ᶠ v in 𝓝 u, ∀ t, ContDiffAt ℝ k f (v t) :=
  tube fun t => (h t).eventually (by simp)

theorem lift_continuous {f : E → F} {u : C(K,E)}
    (h : ∀ t, ContDiffAt ℝ 0 f (u t)) : ContinuousAt (lift f) u := by
  have hv : Continuous (fun z : C(K,E) × K => z.1 z.2) := continuous_eval
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hb : ∀ᶠ v in 𝓝 u, ∀ t ∈ (univ : Set K), ‖f (v t) - f (u t)‖ < ε/2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have h₁ : ContinuousAt (fun z : C(K,E) × K => f (z.1 z.2)) (u,t) :=
      (h t).continuousAt.comp (f := fun z : C(K,E) × K => z.1 z.2) hv.continuousAt
    have h₂ : ContinuousAt (fun z : C(K,E) × K => f (u z.2)) (u,t) :=
      (h t).continuousAt.comp (f := fun z : C(K,E) × K => u z.2)
        (u.continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    exact (h₁.sub h₂).norm.tendsto.eventually (eventually_lt_nhds
      (show ‖f (u t) - f (u t)‖ < ε/2 by simpa using half_pos hε))
  filter_upwards [hb,regular_near (k := 0) h] with v h' hv'
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro t
  change ‖lift f v t - lift f u t‖ ≤ _
  rw [lift_apply (fun t => (hv' t).continuousAt),lift_apply (fun t => (h t).continuousAt)]
  exact (h' t (mem_univ _)).le

omit [TopologicalSpace K] [CompactSpace K] in
theorem taylor_pair {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (x,x), ‖f p.1 - f p.2 - fderiv ℝ f p.2 (p.1-p.2)‖ ≤ ε * ‖p.1-p.2‖ := by
  have hs := hf.hasStrictFDerivAt hf.differentiableAt_one.hasFDerivAt one_ne_zero
  have hd := (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hnear := (hd.comp (continuousAt_snd (p := (x,x)))).tendsto.eventually
    (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hs.isLittleO.def (half_pos hε),hnear] with p h h'
  have hd' : ‖fderiv ℝ f x - fderiv ℝ f p.2‖ ≤ ε/2 := by
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp h').le
  have h₁ := (fderiv ℝ f x - fderiv ℝ f p.2).le_of_opNorm_le hd' (p.1-p.2)
  have he : f p.1 - f p.2 - fderiv ℝ f p.2 (p.1-p.2) =
      (f p.1 - f p.2 - fderiv ℝ f x (p.1-p.2)) +
        (fderiv ℝ f x - fderiv ℝ f p.2) (p.1-p.2) := by
    change _ = _ + (fderiv ℝ f x (p.1-p.2) - fderiv ℝ f p.2 (p.1-p.2))
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h h₁).trans (by rw [← add_mul,add_halves]))

theorem lift_diff {f : E → F} {u : C(K,E)} (h : ∀ t, ContDiffAt ℝ 1 f (u t)) :
    HasFDerivAt (lift f) (pointwise K E F (lift (fderiv ℝ f) u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hv : Continuous (fun z : C(K,E) × K => z.1 z.2) := continuous_eval
  let Q (v : C(K,E)) (t : K) := ‖f (v t) - f (u t) - fderiv ℝ f (u t) (v t - u t)‖ ≤
    ε * ‖v t - u t‖
  have hb : ∀ᶠ v in 𝓝 u, ∀ t ∈ (univ : Set K), Q v t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hc : ContinuousAt (fun z : C(K,E) × K => (z.1 z.2,u z.2)) (u,t) :=
      hv.continuousAt.prodMk (u.continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    exact hc.tendsto.eventually (taylor_pair (h t) hε)
  have hd (t : K) := ((h t).fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [hb,regular_near (k := 1) h] with v h' hv'
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (v-u)))).mpr
  intro t
  change ‖lift f v t - lift f u t - pointwise K E F (lift (fderiv ℝ f) u) (v-u) t‖ ≤ _
  rw [lift_apply (fun t => (hv' t).continuousAt),lift_apply (fun t => (h t).continuousAt),
    pointwise_apply,lift_apply hd]
  exact (h' t (mem_univ _)).trans (mul_le_mul_of_nonneg_left
    ((v-u).norm_coe_le_norm t) hε.le)

universe u
theorem lift_regular {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {α : C(K,E)} {k : ℕ} (h : ∀ t, ContDiffAt ℝ k f (α t)) :
    ContDiffAt ℝ k (lift f) α := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨{v | ∀ t, ContDiffAt ℝ 0 f (v t)},regular_near h,
      fun _ hv => (lift_continuous hv).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    have h₁ (t : K) : ContDiffAt ℝ (↑n+1) f (α t) := by simpa using h t
    have hd (t : K) := (h₁ t).fderiv_right (m := n) le_rfl
    refine ⟨(pointwise K E F) ∘ lift (fderiv ℝ f),
      ⟨{v | ∀ t, ContDiffAt ℝ (↑n+1) f (v t)},?_,?_⟩,?_⟩
    · change ∀ᶠ v in 𝓝 α, ∀ t, ContDiffAt ℝ (↑n+1) f (v t)
      simpa only [Nat.cast_succ] using regular_near h
    · intro v hv
      exact lift_diff fun t => (hv t).of_le (by
        exact le_add_self)
    exact (pointwise K E F).contDiff.contDiffAt.comp α (ih hd)

end Vacuum.Global.Paths
