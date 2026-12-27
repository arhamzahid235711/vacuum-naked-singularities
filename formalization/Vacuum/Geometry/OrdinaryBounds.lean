module

public import Vacuum.Geometry.TracePatch
import Mathlib.Tactic.Positivity

/-!
UE-004. Ordinary coordinate-word bounds, including at the boundary
of the two *closed* angular squares. Eventual equalities are taken
in the ambient chart so boundary derivatives are genuine derivatives.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set
open scoped Topology

structure Ordinary (k : ℕ) (f : ℕ → Vec → ℝ) (S : Set Vec) : Prop where
  regular : ∀ᶠ j in atTop, ∀ x ∈ S, ContDiffAt ℝ k (f j) x
  bound : ∀ w : List Slot, w.length ≤ k →
    ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ x ∈ S, |Cap.jet w (f j) x| ≤ A

namespace Ordinary

variable {S T : Set Vec} {f g : ℕ → Vec → ℝ} {k m : ℕ} {w : List Slot}

theorem jet_append (i : Slot) (v : Vec → ℝ) :
    Cap.jet (w ++ [i]) v = Cap.jet w (D (axis i) v) := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [List.cons_append,Cap.jet_cons,Cap.jet_cons,ih]

theorem jet_germ {a b : Vec → ℝ} {x : Vec} (he : a =ᶠ[𝓝 x] b) :
    Cap.jet w a x = Cap.jet w b x := by
  induction w generalizing x with
  | nil => exact he.self_of_nhds
  | cons i w ih =>
    exact D_congr ((eventually_eventually_nhds.mpr he).mono fun _ hy => ih hy) _

theorem congr (h : Ordinary k f S)
    (he : ∀ᶠ j in atTop, ∀ x ∈ S, g j =ᶠ[𝓝 x] f j) : Ordinary k g S := by
  constructor
  · filter_upwards [h.regular,he] with j hj hj' x hx
    exact (hj x hx).congr_of_eventuallyEq (hj' x hx)
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,he] with j hj hj' x hx
  rw [jet_germ (hj' x hx)]
  exact hj _ hx

theorem restrict (h : Ordinary k f S) (ht : T ⊆ S) : Ordinary k f T := by
  refine ⟨h.regular.mono fun _ hj _ hx => hj _ (ht hx),fun w hw => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  exact ⟨A,hA,ha.mono fun _ hj _ hx => hj _ (ht hx)⟩

theorem lower (h : Ordinary k f S) (hm : m ≤ k) : Ordinary m f S :=
  ⟨h.regular.mono fun _ hj _ hx => (hj _ hx).of_le (Nat.cast_le.mpr hm),
    fun w hw => h.bound w (hw.trans hm)⟩

theorem value (h : Ordinary k f S) :
    ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ x ∈ S, |f j x| ≤ A :=
  h.bound [] (by simp)

theorem dir (h : Ordinary (k+1) f S) (i : Slot) :
    Ordinary k (fun j => D (axis i) (f j)) S := by
  refine ⟨?_,fun w hw => ?_⟩
  · filter_upwards [h.regular] with j hj x hx
    exact D_regular _ (hj x hx) (by simp)
  obtain ⟨A,hA,ha⟩ := h.bound (w ++ [i]) (by simp; omega)
  exact ⟨A,hA,ha.mono fun _ hj x hx => by rw [← jet_append]; exact hj _ hx⟩

theorem assemble
    (hr : ∀ᶠ j in atTop, ∀ x ∈ S, ContDiffAt ℝ k (f j) x)
    (hv : ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ x ∈ S, |f j x| ≤ A)
    (hd : ∀ m, k = m+1 → ∀ i, Ordinary m (fun j => D (axis i) (f j)) S) :
    Ordinary k f S := by
  refine ⟨hr,fun w hw => ?_⟩
  cases w using List.reverseRecOn with
  | nil => exact hv
  | append_singleton w i =>
    simp only [List.length_append,List.length_singleton] at hw
    obtain ⟨A,hA,ha⟩ := (hd (k-1) (by omega) i).bound w (by omega)
    exact ⟨A,hA,ha.mono fun _ hj x hx => by rw [jet_append]; exact hj _ hx⟩

theorem patch (h : Ordinary (k+1) f S) (ho : IsOpen T) (ht : T ⊆ S) :
    Cap.Patch false k f T := by
  have ht' := h.restrict ht
  refine ⟨ho,ht'.regular,fun w hw => ?_⟩
  obtain ⟨A,hA,ha⟩ := ht'.bound w (hw.1.trans (Nat.le_succ _))
  choose B hB hb using fun i : Slot => ht'.bound (i :: w) (by simpa using hw.1)
  refine ⟨A+∑ i,B i,add_nonneg hA (Finset.sum_nonneg fun i _ => hB i),?_⟩
  filter_upwards [ha,eventually_all.mpr hb] with j hj hj' x hx
  refine ⟨(hj _ hx).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => hB i)),fun i _ => ?_,by simp⟩
  exact (hj' i x hx).trans ((Finset.single_le_sum (fun l _ => hB l)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left hA))

end Ordinary

end Vacuum.Geometry.Spin.Spherical.Calc
