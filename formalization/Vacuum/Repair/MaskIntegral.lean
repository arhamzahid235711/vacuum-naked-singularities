module

public import Vacuum.Repair.DomainWeight

/-!
# Vanishing of the weighted divergence and regularity of partial derivatives
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {T R t a c b : ℝ} {p : Space} {F : Spacetime} {z : Event}

lemma smooth_td (h : SmoothAt F z) : SmoothAt (td F) z := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun y : Event => fun s => F (s,y.2))) (z,z.1) :=
    h.comp (f := fun y : Event × ℝ => (y.2,y.1.2)) _
      (contDiffAt_snd.prodMk (contDiffAt_fst.snd))
  exact (hh.fderiv (g := Prod.fst) (m := ∞) contDiffAt_fst (by simp)).clm_apply
    (contDiffAt_const (c := (1:ℝ)))

lemma smooth_sd (h : SmoothAt F z) (k : Index) : SmoothAt (sd k F) z := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun y : Event => atTime F y.1)) (z,z.2) :=
    h.comp (f := fun y : Event × Space => (y.1.1,y.2)) _
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply
    (contDiffAt_const (c := axis k))

def Regular (T : ℝ) (p : Space) (R : ℝ) (F : Spacetime) : Prop :=
  ∀ z ∈ cyl T p R, SmoothAt F z

namespace Regular

lemma add {G : Spacetime} (h : Regular T p R F) (k : Regular T p R G) :
    Regular T p R (F+G) := fun z hz => (h z hz).add (k z hz)

lemma mul {G : Spacetime} (h : Regular T p R F) (k : Regular T p R G) :
    Regular T p R (F*G) := fun z hz => (h z hz).mul (k z hz)

lemma time (h : Regular T p R F) : Regular T p R (td F) :=
  fun z hz => smooth_td (h z hz)

lemma space (h : Regular T p R F) (i : Index) : Regular T p R (sd i F) :=
  fun z hz => smooth_sd (h z hz) i

lemma masked (h : Regular T p R F) (a c : ℝ) : Regular T p R (mask p a c * F) :=
  fun z hz => (mask_smooth _ _ _).contDiffAt.mul (h z hz)

lemma at_ball (h : Regular T p R F) (ht : |t| < T) (hb : b < R)
    {x : Space} (hx : x ∈ closedBall p b) : SmoothAt F (t,x) :=
  h (t,x) ⟨ht, (show ‖x-p‖ ≤ b by simpa [mem_closedBall,dist_eq_norm] using hx).trans_lt hb⟩

lemma int (h : Regular T p R F) (ht : |t| < T) (hb : b < R) :
    IntegrableOn (atTime F t) (closedBall p b) :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (fun _ hx => (smooth_space (h.at_ball ht hb hx)).continuousAt.continuousWithinAt)

lemma derivative (h : Regular T p R F) (ht : |t| < T) (hb : b < R) :
    HasDerivAt (energyIn p b F) (energyIn p b (td F) t) t :=
  energy_derivative ht fun _ hs _ hx => h.at_ball hs hb hx

end Regular

lemma mask_zero_region (F : Spacetime) (ht : 0 ≤ a-c*t) (ha : a-c*t ≤ b)
    {x : Space} (hx : x ∉ closedBall p b) :
    atTime (mask p a c * F) t =ᶠ[𝓝 x] 0 := by
  have hh : b < ‖x-p‖ := by simpa [mem_closedBall,dist_eq_norm] using hx
  filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
    (lt_mem_nhds hh)] with y hy
  have he := mask_outside (z := (t,y)) (p := p) ht (ha.trans (le_of_lt hy))
  simp [atTime,he]

lemma Regular.test (h : Regular T p R F) (ht : |t| < T) (hb : b < R)
    (ht' : 0 ≤ a-c*t) (ha : a-c*t ≤ b) : Test (atTime (mask p a c * F) t) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closedBall p b
    · exact smooth_space ((h.masked a c).at_ball ht hb hx)
    exact contDiffAt_const.congr_of_eventuallyEq (mask_zero_region F ht' ha hx)
  exact HasCompactSupport.intro (isCompact_closedBall p b)
    (fun _ hx => (mask_zero_region F ht' ha hx).eq_of_nhds)

theorem Regular.cancel (h : Regular T p R F) (ht : |t| < T) (hb : b < R)
    (ht' : 0 ≤ a-c*t) (ha : a-c*t ≤ b) (k : Index) :
    energyIn p b (sd k (mask p a c * F)) t = 0 := by
  have hg := h.test ht hb ht' ha
  unfold energyIn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact jet_cancel hg.smooth hg.compact [k] (by simp)
  intro x hx
  change fderiv ℝ (atTime (mask p a c * F) t) x (axis k) = 0
  rw [(mask_zero_region F ht' ha hx).fderiv_eq]
  simp


end Wave
end Vacuum.Repair
