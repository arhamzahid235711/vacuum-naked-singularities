module

public import Vacuum.Geometry.JetConnections
import Mathlib.Tactic.Positivity

/-! From ordinary component bounds to the signed conormal hierarchy.
The calculation is on the entire compact collar, including u=0.
No inverse weight is applied before proving the vanishing estimate. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex
open scoped Topology ContDiff

def Priced {P : Type*} (s : Table P) (F : P → ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ p, F p ≤ A*(s.e p)^2

variable {P : Type*} {s : Table P} {n m : ℕ} {f g : P → Scalar} {F G : P → ℝ}

namespace Priced

theorem add (h : Priced s F) (k : Priced s G) : Priced s (fun p => F p+G p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  exact ⟨A+B,by positivity,fun p => (add_le_add (ha p) (hb p)).trans_eq (add_mul ..).symm⟩

theorem sum {ι : Type*} (J : Finset ι) {a : ι → P → ℝ}
    (h : ∀ i ∈ J, Priced s (a i)) :
    Priced s (fun p => ∑ i ∈ J, a i p) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,fun _ => by simp⟩
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mono (h : Priced s F) (k : ∀ p, G p ≤ F p) : Priced s G := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun p => (k p).trans (ha p)⟩

theorem scale (h : Priced s F) {c : ℝ} (hc : 0 ≤ c) : Priced s (fun p => c * F p) := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨c*A,by positivity,
    fun p => (mul_le_mul_of_nonneg_left (ha p) hc).trans_eq (mul_assoc ..).symm⟩

end Priced

namespace Close

theorem direction (h : Close s (n+1) f g) (hb : ∀ p, s.x p ∈ broad) (i : Slot) :
    Close s n (fun p => du i (f p)) (fun p => du i (g p)) := by
  by_cases hi : i=0
  · subst i
    have hu : Close s n (fun _ => U) (fun _ => U) :=
      fixed broad_compact hb (fun x _ => U_reg x _)
    exact (hu.mul (h.der 0)).congr (fun _ => Eventually.of_forall fun x => (normal_u _ x).symm)
      (fun _ => Eventually.of_forall fun x => (normal_u _ x).symm)
  have he (g : Scalar) : du i g = D (axis i) g := by
    funext x
    simp [du,conormal,hi]
  simp only [he]
  exact h.der i

theorem word (h : Close s n f g) (hb : ∀ p, s.x p ∈ broad) (w : List Slot)
    (hw : m+w.length ≤ n) : Close s m (fun p => iter w (f p)) (fun p => iter w (g p)) := by
  induction w generalizing m with
  | nil => exact h.of_le hw
  | cons i w ih =>
    simp only [List.length_cons] at hw
    exact (ih (m:=m+1) (by omega)).direction hb i

theorem sq (h : Close s n f (fun _ _ => 0)) :
    Priced s (fun p => normSq (f p (s.x p))) := by
  obtain ⟨A,hA,ha⟩ := h.here
  refine ⟨A^2,by positivity,?_⟩
  intro p
  simp only [normSq_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (ha p).2.2) 2

theorem small_word (h : Close s n f (fun _ _ => 0)) (hb : ∀ p, s.x p ∈ broad)
    (w : List Slot) (hw : m+w.length ≤ n) :
    Close s m (fun p => iter w (f p)) (fun _ _ => 0) := by
  simpa only [Reference.iter_zero] using h.word hb w hw

theorem price (h : Close s n f (fun _ _ => 0)) (hb : ∀ p, s.x p ∈ broad) :
    Priced s (fun p => sumSq n (f p) (s.x p)) := by
  unfold sumSq
  apply Priced.sum
  intro w hw
  exact (h.small_word hb w (m:=0) (by simpa using (mem_bundle _ _).mp hw)).sq

theorem direction_small (h : Close s (n+1) f (fun _ _ => 0))
    (hb : ∀ p, s.x p ∈ broad) (i : Slot) :
    Close s n (fun p => du i (f p)) (fun _ _ => 0) :=
  h.small_word hb [i] le_rfl

theorem price_angular (h : Close s (n+1) f (fun _ _ => 0)) (hb : ∀ p, s.x p ∈ broad) :
    Priced s (fun p => angularSum n (f p) (s.x p)) :=
  ((h.direction_small hb 2).price hb).add ((h.direction_small hb 3).price hb)

end Close

namespace Trial

theorem curvature_price (hm : m+2 ≤ n) (i : Fin 5) :
    Priced (base n) (fun p => sumSq m (fun y => W p.M p.E y i) p.x) :=
  (weyl hm i).price compact_mem

theorem angular_price (hm : m+2 ≤ n) (i : Entry) :
    Priced (base n) (fun p => angularSum m (connectionField p.M p.E i) p.x) :=
  (connection hm i).price_angular compact_mem

theorem connection_price (hm : m+1 ≤ n) (i : Entry) :
    Priced (base n) (fun p => sumSq m (connectionField p.M p.E i) p.x) :=
  (connection hm i).price compact_mem

end Trial
end Vacuum.Geometry.Spin.Spherical.Launch
