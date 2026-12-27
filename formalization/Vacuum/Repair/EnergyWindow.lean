module

public import Vacuum.Repair.InitialSlot

/-!
# Exact physical Cauchy values and estimates on later cuts in the same top order
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder.System

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} {q : Event}
    {b C ℓ e T : ℝ}

lemma mapped_window {f : κ → Base ι → ℝ} {U : Wave.Field ι} {V : Wave.Field κ}
    (cost : costAt f m q b C) (hw : window m q.2 ℓ e U)
    (he : e ≤ b) (hℓ : 0 < ℓ) (hl : ℓ ≤ b) (hc : 0 ≤ C)
    (hv : ∀ x, ‖x-q.2‖ < 2*ℓ → ∀ i, V i x = f i ((q.1,x),atPoint U x)) :
    window m q.2 ℓ (C*e) V := by
  obtain ⟨D,hd,hs,heq⟩ := hw
  obtain ⟨W,hW,hz,hw⟩ := cost D hd (hs.trans he) ℓ hℓ hl
  refine ⟨W,hW,hz.trans (mul_le_mul_of_nonneg_left hs hc),fun x hx i => ?_⟩
  have hx' : ‖(q.2+ℓ • x)-q.2‖ < 2*ℓ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ,mul_comm]
    exact mul_lt_mul_of_pos_right hx hℓ
  have ht : atPoint D x = atPoint U (q.2+ℓ • x) := funext (heq x hx)
  rw [hw x hx.le i,ht,hv _ hx' i]
  rfl

namespace Equation

variable {Q : Equation ι} {D E : Wave.Field ι} {Y : Column (Slot ι)}
    {W : ℝ → Wave.Field (Slot ι)} {A : Wave.Field (Slot ι)}

def Start (Q : Equation ι) (q : Event) (ℓ : ℝ) (D E : Wave.Field ι) (Y : Column (Slot ι)) : Prop :=
  ∀ x, ‖x-q.2‖ < 2*ℓ → ∀ i, Y i (q.1,x) = Q.setup i ((q.1,x),atPoint (initialJet D E) x)

theorem setup_window (hc : costAt Q.setup m q b C) (hw : window m q.2 ℓ e (initialJet D E))
    (he : e ≤ b) (hℓ : 0 < ℓ) (hl : ℓ ≤ b) (hp : 0 ≤ C) :
    ∃ U : Wave.Field (Slot ι), Slice 4 U ∧ size m U ≤ C*e ∧
      ∀ W : ℝ → Wave.Field (Slot ι),
        W q.1 = (fun i x => U i (unitSpace q ℓ x)) → Q.Start q ℓ D E (column W) := by
  obtain ⟨U,hs,he',hu⟩ := mapped_window hc hw he hℓ hl hp
    (V:=fun i x => Q.setup i ((q.1,x),atPoint (initialJet D E) x)) (fun _ _ _ => rfl)
  refine ⟨U,hs,he',fun W hw x hx i => ?_⟩
  have hh : ‖unitSpace q ℓ x‖ < 2 := by
    rw [unitSpace,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hℓ),inv_mul_lt_iff₀ hℓ,
      mul_comm]
    exact hx
  change W q.1 i x = _
  rw [hw]
  simpa only [unitSpace,smul_inv_smul₀ hℓ.ne',add_sub_cancel] using hu _ hh i

lemma slice_mem (hT : 0 < T) (hℓ : 0 < ℓ) {x : Space} (hx : ‖x-q.2‖ < 2*ℓ) :
    (q.1,x) ∈ interiorBox q ℓ T :=
  ⟨by simpa using mul_pos hT hℓ,hx⟩

theorem Start.agreement (h : Q.Start q ℓ D E Y) (hT : 0 < T) (hℓ : 0 < ℓ)
    (hp : Q.Patch (interiorBox q ℓ T) Y) : agrees q ℓ D E (unknown Y) := by
  intro x hx i
  exact ⟨h _ hx (i,qSlot),(hp.time (slice_mem hT hℓ hx) i).trans (h _ hx (i,tSlot))⟩

theorem Start.consistent (h : Q.Start q ℓ D E Y) (hT : 0 < T) (hℓ : 0 < ℓ)
    (hp : Q.Patch (interiorBox q ℓ T) Y) : Q.Consistent (interiorBox q ℓ T) Y := by
  apply hp.consistent
  intro x hx
  apply hp.align (slice_mem hT hℓ hx)
  have hs := h.agreement hT hℓ hp
  have he (i : ι) : atTime (unknown Y i) q.1 =ᶠ[𝓝 x] D i := by
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt
      (x:=x) |>.eventually (gt_mem_nhds hx)] with y hy
    exact (hs _ hy i).1
  have hv : record (unknown Y) (q.1,x) = ((q.1,x),atPoint D x) :=
    Prod.ext rfl (funext fun i => (hs x hx i).1)
  intro d i
  refine (h x hx (i,dSlot d)).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [frame,hv,sd,diff,(he i).fderiv_eq]
  rfl

end Equation
end LocalWave
end Vacuum.Repair
