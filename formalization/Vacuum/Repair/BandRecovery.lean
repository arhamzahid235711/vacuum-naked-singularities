module

public import Vacuum.Repair.CompactPreparation

/-!
# Descent of the truncated first-order strip to the prescribed wave equation
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι : Type} [Fintype ι] {m : ℕ} {R S a M ℓ c : ℝ}
    {D E : Wave.Field ι} {Y : Column (Slot ι)} {Q : Equation ι}
    {P : Event × Inputs ι → Prop}

def region (a S R : ℝ) := {z : Event | z.1 ∈ Quasi.band a S ∧ ‖z.2‖ < R}

lemma region_open (a S R : ℝ) : IsOpen (region a S R) :=
  (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_snd.norm continuous_const)

lemma region_initial (ha : 0 < a) (hs : 0 ≤ S) : (0:ℝ) ∈ Quasi.band a S :=
  ⟨neg_lt_zero.mpr ha,by linarith⟩

lemma contains_box (hr : 0 < R) (hs : 0 ≤ S) : boxSet 0 (3/2*R) ⊆ boxSet S (2*R) := by
  intro z hz
  obtain ⟨h,hx⟩ := box_mem.mp hz
  exact box_mem.mpr ⟨⟨h.1,h.2.trans hs⟩,by linarith⟩

namespace Equation

lemma from_whole
    (h : (Q.system.truncated R).Whole (restrictTest (Q.admitted P) R) m ℓ c M (Quasi.band a S) Y)
    (hr : 0 < R) : Q.Patch (region a S R) Y := by
  refine ⟨region_open ..,fun i z hz => h.solve.regular i _ hz.1,
    fun z hz => (h.valid z hz.1 hz.2.le).1,fun z hz i => ?_⟩
  exact (h.solve.solve _ hz.1 i).trans (Quasi.rhs_in (z:=z) hr hz.2.le Q.system _ _)

omit [Fintype ι] in
lemma start_compact (hi : sliceAt Y 0 = compactMap R Q.setup (initialJet D E)) (hr : 0 < R) :
    Q.Start (0,0) (R/2) D E Y := by
  intro x hx i
  have hh : ‖x‖ < R := by simpa [two_mul] using hx
  exact (congrFun (congrFun hi i) x).trans
    (scalarCut_in (w:=((0,x),atPoint (initialJet D E) x)) hr hh.le _)

lemma Patch.full_consistent (h : Q.Patch (region a S R) Y)
    (ha : 0 < a) (hs : 0 ≤ S) (hr : 0 < R)
    (hi : sliceAt Y 0 = compactMap R Q.setup (initialJet D E)) :
    Q.Consistent (region a S R) Y ∧
    ∀ x, ‖x‖ < R → ∀ i, unknown Y i (0,x) = D i x ∧ td (unknown Y i) (0,x) = E i x := by
  have hz₀ := region_initial ha hs
  have h₀ (x : Space) (hx : ‖x‖ < R) (i : Slot ι) :
      Y i (0,x) = Q.setup i ((0,x),atPoint (initialJet D E) x) :=
    start_compact hi hr x (by simpa [two_mul] using hx) i
  have hv (x : Space) (hx : ‖x‖ < R) (i : ι) : unknown Y i (0,x) = D i x :=
    h₀ _ hx (i,qSlot)
  have halign (x : Space) (hx : ‖x‖ < R) : Q.Aligned Y (0,x) := by
    apply h.align (z:=(0,x)) ⟨hz₀,hx⟩
    have hf (i : ι) : atTime (unknown Y i) 0 =ᶠ[𝓝 x] D i :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => hv y hy i
    have hq : record (unknown Y) (0,x) = ((0,x),atPoint D x) :=
      Prod.ext rfl (funext (hv _ hx))
    intro d i
    refine (h₀ x hx (i,dSlot d)).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    rw [frame,hq,sd,diff,(hf i).fderiv_eq]
    rfl
  refine ⟨⟨h,fun z hz k i => ?_⟩,fun x hx i => ⟨hv _ hx i,
    (h.time (z:=(0,x)) ⟨hz₀,hx⟩ i).trans (h₀ _ hx (i,tSlot))⟩⟩
  let f (t : ℝ) := Q.recovered Y k i (t,z.2) - sd k (unknown Y i) (t,z.2)
  have hd (s) (hs : s ∈ Quasi.band a S) : HasDerivAt f 0 s :=
    h.slope_ode (z:=(s,z.2)) ⟨hs,hz.2⟩ k i
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo ..).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) hz.1 hz₀
  exact sub_eq_zero.mp (he.trans (sub_eq_zero.mpr (halign _ hz.2 k i)))

lemma band_guard (h : Q.Consistent (region a S R) Y)
    (hv : (Q.system.truncated R).Whole (restrictTest (Q.admitted P) R) m ℓ c M (Quasi.band a S) Y)
    (z : Event) (hz : z ∈ region a S R) : P (z,arguments (unknown Y) z) := by
  rw [← h.jet_read hz]
  exact (hv.valid z hz.1 hz.2.le).2

end Equation
end LocalWave
end Vacuum.Repair

