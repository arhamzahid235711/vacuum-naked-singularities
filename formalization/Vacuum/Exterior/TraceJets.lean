module

public import Vacuum.Exterior.PhysicalVelocity
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Ultrafilter

/-!
Interior angular jets at the limiting null cut
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Slice
open Forward.Travel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {l : Filter ι} {f : ι → Label → E} {g : Label → E} {n : ℕ}

/-- Compact bounds are allowed to depend on the angular patch, but must
be uniform as the negative sheets approach the limiting cut. -/
def control (l : Filter ι) (f : ι → Label → E) (m : ℕ) : Prop :=
  (∀ᶠ i in l, ContDiff ℝ m (f i)) ∧
    ∀ K : Set Label, IsCompact K → ∃ C : ℝ, ∀ᶠ i in l, size m (f i) K C

theorem lower (h : control l f (n+1)) :
    control l (fun i => fderiv ℝ (f i)) n := by
  refine ⟨h.1.mono (fun i hi => hi.fderiv_right (by simp)),fun K hK => ?_⟩
  obtain ⟨C,hc⟩ := h.2 K hK
  refine ⟨C,hc.mono ?_⟩
  intro i hi j hj x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact hi _ (Nat.succ_le_succ hj) _ hx

theorem local_limit (h : control l f (n+1)) (x : Label) (a : E)
    (ha : Tendsto (fun i => f i x) l (𝓝 a)) :
    TendstoUniformlyOnFilter f (fun _ => a) l (𝓝 x) := by
  obtain ⟨C,hc⟩ := h.2 _ (isCompact_closedBall x 1)
  have hx := Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1)
  have hb : Tendsto (fun y : Label => C * ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.continuousAt (x := x)).tendsto.sub
      (tendsto_const_nhds (x := x))).norm.const_mul C
  have ht := ((ha.comp (tendsto_fst (g := 𝓝 x))).dist
    (tendsto_const_nhds (x := a))).add (hb.comp (tendsto_snd (f := l)))
  simp only [dist_self,zero_add] at ht
  refine Metric.tendstoUniformlyOnFilter_iff.mpr (fun ε hε => ?_)
  have hd : ∀ᶠ p : ι × Label in l ×ˢ 𝓝 x,
      dist (f p.1 p.2) (f p.1 x) ≤ C*‖p.2-x‖ := by
    refine eventually_of_mem (prod_mem_prod (h.1.and hc) hx) fun ⟨i,y⟩ hy => ?_
    rw [dist_eq_norm]
    refine (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hy.1.1.differentiable (by simp) u) ?_
      (Metric.mem_closedBall_self (by norm_num)) hy.2
    intro u hu
    simpa only [norm_iteratedFDeriv_one] using hy.1.2 1 (by omega) u hu
  filter_upwards [hd,ht.eventually (gt_mem_nhds hε)] with p hp h'
  rw [dist_comm]
  exact (dist_triangle _ (f p.1 x) _).trans_lt ((add_le_add_left hp _).trans_lt
    (by rw [add_comm];exact h'))

variable [l.NeBot]

theorem continuous_limit (h : control l f (n+1))
    (hp : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p,hp',q,hq,he⟩ := eventually_prod_iff.mp
    (Metric.tendstoUniformlyOnFilter_iff.mp (local_limit h x _ (hp x)) (ε/2) (half_pos hε))
  filter_upwards [hq] with y hy
  rw [dist_comm]
  exact (le_of_tendsto (tendsto_const_nhds.dist (hp y))
    (hp'.mono fun i hi => (he hi hy).le)).trans_lt (half_lt_self hε)

variable [FiniteDimensional ℝ E]

private theorem ultralimit {u : Ultrafilter ι} (h : control (u : Filter ι) f (n+1+1))
    (hp : ∀ y, Tendsto (fun i => f i y) (u : Filter ι) (𝓝 (g y))) (x : Label) :
    ∃ D, HasFDerivAt g D x ∧ Tendsto (fun i => fderiv ℝ (f i) x) (u : Filter ι) (𝓝 D) := by
  have hc := lower h
  obtain ⟨C,hC⟩ := hc.2 {x} (isCompact_singleton)
  let V (i : ι) := fderiv ℝ (f i) x
  have hb : (u.map V : Filter (Label →L[ℝ] E)) ≤ 𝓟 (Metric.closedBall 0 C) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    filter_upwards [hC] with i hi
    simpa [V,Metric.mem_closedBall,norm_iteratedFDeriv_zero] using
      hi 0 (Nat.zero_le _) x rfl
  obtain ⟨D,_,hd⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hb
  rw [Ultrafilter.coe_map] at hd
  refine ⟨D,?_,hd⟩
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (local_limit hc x D hd) ?_
    (Eventually.of_forall hp)
  filter_upwards [tendsto_fst.eventually h.1] with p h'
  exact (h'.differentiable (by simp) _).hasFDerivAt

/-- Bounded second derivatives force every cluster value to be
the derivative of the same pointwise limit. This identifies the
whole one-sided trace, with no choice of a subsequence. -/
theorem next (h : control l f (n+1+1))
    (hp : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Differentiable ℝ g ∧ ∀ x, Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (fderiv ℝ g x)) := by
  have hc (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l) (x : Label) :
      HasFDerivAt g (fderiv ℝ g x) x ∧
        Tendsto (fun i => fderiv ℝ (f i) x) (u : Filter ι) (𝓝 (fderiv ℝ g x)) := by
    have hu' : control (u : Filter ι) f (n+1+1) :=
      ⟨h.1.filter_mono hu,fun K hK => (h.2 K hK).imp fun _ ha => ha.filter_mono hu⟩
    obtain ⟨D,hd,ht⟩ := ultralimit hu' (fun y => (hp y).mono_left hu) x
    rw [hd.fderiv]
    exact ⟨hd,ht⟩
  exact ⟨fun x => (hc _ (Ultrafilter.of_le l) x).1.differentiableAt,
    fun x => (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => (hc u hu x).2⟩


theorem regular (h : control l f (n+1))
    (hp : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : ContDiff ℝ n g := by
  induction n generalizing E with
  | zero => simpa using continuous_limit h hp
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    obtain ⟨hd,ht⟩ := next h hp
    exact ⟨hd,by simp,ih (lower h) ht⟩

/-- The angular position can also move as the native negative
parameter tends to the last cut. -/
theorem moving (h : control l f (n+1)) (hp : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {j : ℕ} (hj : j ≤ n) (x : Label) :
    Tendsto (fun p : ι × Label => iteratedFDeriv ℝ j (f p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ j g x)) := by
  induction j generalizing n E with
  | zero =>
    have ht : Tendsto (fun p : ι × Label => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) :=
      Metric.tendsto_nhds.mpr fun ε hε =>
        (Metric.tendstoUniformlyOnFilter_iff.mp (local_limit h x _ (hp x)) ε hε).mono fun p hh =>
          (dist_comm _ _).trans_lt hh
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Label E).symm.continuous.continuousAt.tendsto.comp ht
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ht := ih (lower h) (next h hp).2 (Nat.le_of_succ_le_succ hj)
      simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
      exact (continuousMultilinearCurryRightEquiv' ℝ j Label E).symm.continuous.continuousAt.tendsto.comp ht

theorem retain (h : control l f (n+1)) (hp : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {K : Set Label} {C : ℝ} (hb : ∀ᶠ i in l, size n (f i) K C) : size n g K C := by
  intro j hj x hx
  have ht := (moving h hp hj x).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  exact le_of_tendsto ht.norm (hb.mono fun i hi => hi j hj _ hx)

end Slice
end Latitude
end Vacuum.Exterior
