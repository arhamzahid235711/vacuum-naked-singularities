module

public import Vacuum.Exterior.Forward

/-!
# Dependence of the forward tensor evolution on initial direction

Use the finite-order variational equations for the joint angular and
tensor trajectory. Compact sets are local in the initial position.
The order lost here is one derivative of the vector field.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
  {K : Set X} {q : X → E} {T : ℝ} {w : ℝ → X → E}

abbrev fixed (T : ℝ) (K : Set X) (n : ℕ) (w : ℝ → X → E) :=
  Jets (⊤ : Filter Unit) 0 T K n (fun _ => w) w

theorem time_independent (T : ℝ) (K : Set X) (hq : ContDiff ℝ n q) :
    fixed T K n (fun _ => q) := by
  have h0 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : X → E),
      Continuous q → fixed T K 0 (fun _ => q) := by
    intro E _ _ q hc
    have ha : ContinuousOn (Function.uncurry fun _ : ℝ => q) (strip 0 T K) :=
      (hc.comp continuous_snd).continuousOn
    exact Jets.zero.mpr ⟨ha,Eventually.of_forall fun _ => ha,
      tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa⟩
  induction n generalizing E with
  | zero => exact h0 q hq.continuous
  | succ n ih =>
    have ha : Active 0 T K (fun _ => q) :=
      fun _ _ _ _ => Eventually.of_forall fun _ => hq.differentiable (by simp) _
    have hf : ContDiff ℝ n (seed q) :=
      (hq.of_le (by simp)).prodMk (hq.fderiv_right (by simp))
    exact Jets.succ.mpr ⟨(h0 _ hq.continuous).base,ha,Eventually.of_forall fun _ => ha,ih hf⟩

theorem at_time (hw : fixed T K n w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Data (⊤ : Filter Unit) K n (fun _ => w t) (w t) := by
  induction n generalizing E with
  | zero =>
    have hc : ContinuousOn (w t) K :=
      hw.base.ref.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht,hx⟩)
    exact Data.of_continuous hc (Eventually.of_forall fun _ => hc)
      (tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa)
  | succ n ih =>
    obtain ⟨h0,hd,_,hn⟩ := Jets.succ.mp hw
    have hc : ContinuousOn (w t) K :=
      h0.ref.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht,hx⟩)
    have hb : Data (⊤ : Filter Unit) K 0 (fun _ => w t) (w t) :=
      Data.of_continuous hc (Eventually.of_forall fun _ => hc)
        (tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa)
    exact Jets.succ.mpr ⟨hb.base,fun _ _ => hd _ ht,Eventually.of_forall fun _ _ _ => hd _ ht,
      ih hn⟩


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] {f : E → E}

theorem regular (hf : ContDiff ℝ (n+1:ℕ) f) (hq : ContDiff ℝ n q)
    (hi : ∀ x, w 0 x = q x) (hd : ∀ x, Evolves (fun _ => f) (fun t => w t x))
    (hT : 0 ≤ T) : ContDiff ℝ n (w T) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨r,hr,L,h⟩ :=
    local_bunch (hf.of_le (by simp)) hi hd hT x hq.continuous.continuousAt
  let K := closedBall x r
  let J := closedBall x (r/2)
  have hK : J ⊆ interior K :=
    (closedBall_subset_ball (half_lt_self hr)).trans ball_subset_interior_closedBall
  have hq' : Data (⊤ : Filter Unit) K n (fun _ => q) q :=
    Data.static (fun _ _ => hq.contDiffAt)
  have hh : fixed T J n w :=
    h.iterate hT (isCompact_closedBall ..) (convex_closedBall ..)
      (isCompact_closedBall ..) (isCompact_closedBall ..) hK
      (time_independent T _ hf) hq' (Eventually.of_forall fun _ => h)
  exact ((at_time hh ⟨hT,le_rfl⟩).classical (isCompact_closedBall ..)).1 x
    (ball_subset_interior_closedBall (mem_ball_self (half_pos hr)))

/-- Time as a constant extra state variable. The square allows the
parameter to vary in a genuine neighborhood at the initial endpoint. -/
def rescale (f : E → E) (z : ℝ × E) : ℝ × E := (0,z.1^2 • f z.2)

theorem squared (hf : ContDiff ℝ (n+1:ℕ) f) (hq : ContDiff ℝ n q)
    (hi : ∀ x, w 0 x = q x) (hd : ∀ x, Evolves (fun _ => f) (fun t => w t x)) :
    ContDiff ℝ n (fun z : ℝ × X => w (z.1^2) z.2) := by
  let y := fun t (z : ℝ × X) => (z.1,w (z.1^2*t) z.2)
  have hg : ContDiff ℝ (n+1:ℕ) (rescale f) :=
    contDiff_const.prodMk ((contDiff_fst.pow 2).smul (hf.comp contDiff_snd))
  have hw (z : ℝ × X) : Evolves (fun _ => rescale f) (fun t => y t z) := by
    intro t ht
    have hx : MapsTo (fun u => z.1^2*u) (Ici 0) (Ici 0) :=
      fun _ hu => mul_nonneg (sq_nonneg _) hu
    have hh : HasDerivAt (fun u => z.1^2*u) (z.1^2) t := by
      simpa using (hasDerivAt_id' t).const_mul (z.1^2)
    exact (hasDerivAt_const t z.1).hasDerivWithinAt.prodMk
      ((hd z.2 _ (hx ht)).scomp t hh.hasDerivWithinAt hx)
  have he := regular hg (contDiff_fst.prodMk (hq.comp contDiff_snd))
    (show ∀ z : ℝ × X, y 0 z = (z.1,q z.2) by simp [y,hi]) hw zero_le_one
  simpa [y] using he.snd

theorem joint (hf : ContDiff ℝ (n+1:ℕ) f) (hq : ContDiff ℝ n q)
    (hi : ∀ x, w 0 x = q x) (hd : ∀ x, Evolves (fun _ => f) (fun t => w t x))
    {z : ℝ × X} (hz : 0 < z.1) : ContDiffAt ℝ n (Function.uncurry w) z := by
  have hs : ContDiffAt ℝ n (fun q : ℝ × X => (Real.sqrt q.1,q.2)) z :=
    (contDiffAt_fst.sqrt hz.ne').prodMk contDiffAt_snd
  refine ((squared hf hq hi hd).contDiffAt.comp z hs).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with y hy
  change w y.1 y.2 = w ((Real.sqrt y.1)^2) y.2
  rw [Real.sq_sqrt (le_of_lt hy)]

end Forward
end Vacuum.Exterior
