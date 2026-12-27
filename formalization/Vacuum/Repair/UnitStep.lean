module

public import Vacuum.Repair.AssembleWindow

/-!
# A uniform physical box at each center and a stationary exterior
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder.System

variable {ι : Type} [Fintype ι] {m : ℕ} {p : Space}
    {t T ℓ M e R c : ℝ} {D : Wave.Field ι}
    {Q : Quasi ι} {P : Base ι → Prop}

structure Profile (m : ℕ) (ℓ M : ℝ) (D : Wave.Field ι) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (D i)
  sample : ∀ p, window m p ℓ M D

lemma window.mono {b : ℝ} (h : window m p ℓ M D) (he : M ≤ b) :
    window m p ℓ b D := by
  obtain ⟨V,hv,hs,ht⟩ := h
  exact ⟨V,hv,hs.trans he,ht⟩

lemma Profile.mono {b : ℝ} (h : Profile m ℓ M D) (he : M ≤ b) :
    Profile m ℓ b D := ⟨h.smooth,fun p => (h.sample p).mono he⟩

lemma slice_smooth {S : Set Event} {U : Column ι} (h : Q.Solution S U)
    (ht : ∀ x, (t,x) ∈ S) (i : ι) : ContDiff ℝ ∞ (sliceAt U t i) :=
  contDiff_iff_contDiffAt.mpr fun x => smooth_space (h.regular i _ (ht x))

namespace Quasi

def allowed (Q : Quasi ι) (P : Base ι → Prop) (c : ℝ) (w : Base ι) :=
  Q.smooth w ∧ P w ∧ Signal c (Q.matrix w)

structure UnitStep (Q : Quasi ι) (P : Base ι → Prop) (m : ℕ)
    (t T c ℓ M : ℝ) (p : Space) (D : Wave.Field ι) (Y : Column ι) : Prop where
  solve : Q.Solution (interiorBox (t,p) ℓ T) Y
  valid : ∀ z ∈ interiorBox (t,p) ℓ T, P (record Y z)
  speed : ∀ z ∈ interiorBox (t,p) ℓ T, Signal c (Q.matrix (record Y z))
  initial : ∀ x, ‖x-p‖ < 2*ℓ → ∀ i, Y i (t,x) = D i x
  estimate : ∀ s, |s-t| < T*ℓ → window m p ℓ M (sliceAt Y s)

lemma unit_of_box {U : Wave.Field ι} {W : ℝ → Wave.Field ι} (hl : 0 < ℓ)
    (h : Q.Box m (t,p) ℓ T M U W)
    (hp : ∀ z ∈ zone (t,p) ℓ T, Q.allowed P c (z,read W z))
    (hi : ∀ x, ‖x‖ < 2 → ∀ i, U i x = D i (p+ℓ • x)) :
    Q.UnitStep P m t T c ℓ M p D (column W) := by
  refine ⟨⟨fun i z hz => h.base.smooth i z hz.1,
    fun z hz => (hp z (interior_mem hz)).1,
    fun z hz => h.equation z (interior_mem hz)⟩,
    fun z hz => (hp z (interior_mem hz)).2.1,
    fun z hz => (hp z (interior_mem hz)).2.2,?_,
    fun s hs => pull_window (q:=(t,p)) hl hs h.base.energy⟩
  intro x hx i
  obtain ⟨y,hy,rfl⟩ := normalized hl hx
  change W (t,p).1 i (shiftScale p ℓ y) = _
  rw [h.base.init]
  simpa only [unitSpace,shiftScale,add_sub_cancel_left,inv_smul_smul₀ hl.ne'] using hi y hy i

structure Exterior (Q : Quasi ι) (P : Base ι → Prop) (R : ℝ) : Prop where
  smooth : ∀ w : Base ι, R < ‖w.1.2‖ → Q.smooth w
  A : ∀ w : Base ι, R < ‖w.1.2‖ → ∀ k i j, Q.A k i j w = 0
  F : ∀ w : Base ι, R < ‖w.1.2‖ → ∀ i, Q.F i w = 0
  stable : ∀ w : Base ι, R < ‖w.1.2‖ → P w

lemma Exterior.trivial (h : Q.Exterior P R) (hx : R + 2 < ‖p‖) (hl : ℓ ≤ 1)
    (hc : 0 ≤ c) (hD : Profile m ℓ M D) (t T : ℝ) :
    Q.UnitStep P m t T c ℓ M p D (still D) := by
  have hr (z : Event) (hz : z ∈ interiorBox (t,p) ℓ T) : R < ‖z.2‖ := by
    have hd : ‖z.2-p‖ < 2*ℓ := hz.2
    linarith [norm_sub_norm_le p z.2,norm_sub_rev z.2 p]
  refine ⟨⟨fun i z _ => (hD.smooth i).contDiffAt.comp (f:=Prod.snd) z contDiffAt_snd,
    fun z hz => h.smooth (record (still D) z) (hr z hz),?_⟩,fun z hz => h.stable (record (still D) z) (hr z hz),?_,
    fun _ _ _ => rfl,fun _ _ => hD.sample _⟩
  · intro z hz i
    have ha := h.A (record (still D) z) (hr z hz)
    have hf := h.F (record (still D) z) (hr z hz)
    change td (still D i) z = (∑ j, ∑ k, Q.A k i j (record (still D) z) *
      sd k (still D j) z) + Q.F i (record (still D) z)
    simp only [ha,hf,zero_mul,Finset.sum_const_zero,add_zero]
    simp [td,still]
  intro z hz y u
  simp only [moment,matrix,h.A (record (still D) z) (hr z hz),zero_mul,Finset.sum_const_zero,mul_zero,abs_zero]
  exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (total_nonneg _)

end Quasi
end LocalWave
end Vacuum.Repair
