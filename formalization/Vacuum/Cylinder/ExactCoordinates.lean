module

public import Vacuum.Cylinder.CoordinateData

/-!
# Exact spacetime coordinates of the enlarged solution on the inner box
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

namespace System

variable {ι : Type} [Fintype ι] {p d : Event} {ℓ a r t T : ℝ} {m : ℕ}
  {S : System ι} {H : S.valid p r} {U : Wave.Field ι} {x : Space}

def rate (ℓ : ℝ) : Extra → ℝ
  | .inr none => ℓ
  | _ => 0

theorem extra (H : S.valid p r) (V : Wave.Field (Bundle ι)) (i : Extra) (x : Space) :
    H.law.system V (.inr i) x = rate (step (atPoint V x)) i := by
  unfold Law.system
  change (∑ j : Bundle ι, ∑ k, S.principal p k (.inr i) j (atPoint V x) *
      diff k (V j) x) + S.forcing p (.inr i) (atPoint V x) = _
  simp only [principal_left,zero_mul,Finset.sum_const_zero,zero_add]
  rcases i with i|(_|_) <;> rfl

theorem integrate_marker {f : ℝ → ℝ} {v : ℝ}
    (hf : ∀ s, |s| < T → HasDerivAt f v s) (ht : |t| < T) : f t = f 0 + v*t := by
  have hT := (abs_nonneg _).trans_lt ht
  have hd (s) (hs : s ∈ Ioo (-T) T) :
      HasDerivAt (fun a => f a - v*a) 0 s := by
    simpa using (hf s (abs_lt.mpr hs)).fun_sub ((hasDerivAt_id' s).const_mul v)
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo ..).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) (abs_lt.mp ht) (show (0:ℝ) ∈ Ioo (-T) T by simp [hT])
  linarith

def trajectory (H : S.valid p r) (U : Wave.Field ι) (d : Event) (ℓ a T : ℝ) :=
  H.law.profile 4 T (initial d ℓ a U)

abbrev Starts (H : S.valid p r) (m : ℕ) (U : Wave.Field ι) (d : Event) (ℓ a T : ℝ) :=
  Launch H.law m 4 T (initial d ℓ a U)

variable (P : Starts H m U d ℓ a T)
include P

theorem mark_initial (hx : ‖x‖ ≤ 2) (i : Extra) :
    trajectory H U d ℓ a T 0 (.inr i) x = mark d ℓ a 0 i x := by
  unfold trajectory
  rw [P.profile_initial]
  simp [initial,label,gate_inside (by norm_num : (0:ℝ)<2) hx]

theorem mark_velocity (hx : ‖x‖ ≤ 2) (ht : |t| < T) (i : Extra) :
    HasDerivAt (fun s => trajectory H U d ℓ a T s (.inr i) x)
      (rate (step (atPoint (trajectory H U d ℓ a T t) x)) i) t := by
  rw [← extra H]
  exact P.interior ht _ (by linarith)

theorem step_value (hx : ‖x‖ ≤ 2) (ht : |t| < T) :
    step (atPoint (trajectory H U d ℓ a T t) x) = ℓ := by
  have h := integrate_marker (f := fun s => trajectory H U d ℓ a T s (.inr (.inl false)) x)
    (v := 0) (fun s hs => mark_velocity P hx hs (.inl false)) ht
  rw [mark_initial P hx,zero_mul,add_zero] at h
  exact h

theorem mark_value (hx : ‖x‖ ≤ 2) (ht : |t| < T) (i : Extra) :
    trajectory H U d ℓ a T t (.inr i) x = mark d ℓ a t i x := by
  have h := integrate_marker (f := fun s => trajectory H U d ℓ a T s (.inr i) x)
    (v := rate ℓ i) (fun s hs => by
      have he := mark_velocity P hx hs i
      rwa [step_value P hx hs] at he) ht
  rw [h,mark_initial P hx]
  rcases i with (_|_)|(_|_) <;> simp [mark,rate]

end System
end Vacuum.Cylinder
