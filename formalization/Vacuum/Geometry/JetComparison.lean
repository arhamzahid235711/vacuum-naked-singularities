module

public import Vacuum.Geometry.LaunchQuantities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary partial jets with a varying small parameter. Every constant
is uniform over all points and all data in the indexing family. The
model need not be constant or small. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex
open scoped Topology ContDiff

structure Table (P : Type*) where
  x : P → Vec
  e : P → ℝ
  pos : ∀ p, 0 ≤ e p
  small : ∀ p, e p ≤ 1

variable {P : Type*} {s : Table P}

def Cost (s : Table P) (a b : P → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖a p‖ ≤ C ∧ ‖b p‖ ≤ C ∧ ‖a p-b p‖ ≤ C*s.e p

namespace Cost

variable {a b c d : P → ℂ}

theorem add (h : Cost s a b) (k : Cost s c d) :
    Cost s (fun p => a p + c p) (fun p => b p + d p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨A+B,by positivity,fun p => ⟨(norm_add_le ..).trans
    (add_le_add (ha p).1 (hb p).1),(norm_add_le ..).trans
    (add_le_add (ha p).2.1 (hb p).2.1),?_⟩⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (ha p).2.2 (hb p).2.2)

theorem mul (h : Cost s a b) (k : Cost s c d) :
    Cost s (fun p => a p * c p) (fun p => b p * d p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  have hl : A*B ≤ A*B+A*B := le_add_of_nonneg_right (by positivity)
  refine ⟨A*B+A*B,by positivity,?_⟩
  intro p
  refine ⟨((norm_mul_le ..).trans
    (mul_le_mul (ha p).1 (hb p).1 (norm_nonneg _) hA)).trans hl,
    ((norm_mul_le ..).trans
    (mul_le_mul (ha p).2.1 (hb p).2.1 (norm_nonneg _) hA)).trans hl,?_⟩
  rw [show a p*c p-b p*d p = a p*(c p-d p)+(a p-b p)*d p by ring]
  apply (norm_add_le ..).trans
  calc
    _ ≤ A*(B*s.e p)+(A*s.e p)*B := add_le_add
      ((norm_mul_le ..).trans (mul_le_mul (ha p).1 (hb p).2.2 (norm_nonneg _) hA))
      ((norm_mul_le ..).trans
        (mul_le_mul (ha p).2.2 (hb p).2.1 (norm_nonneg _) (mul_nonneg hA (s.pos p))))
    _ = _ := by ring

theorem from_model {C : ℝ} (hC : 0 ≤ C) (h : ∀ p, ‖b p‖ ≤ C)
    (k : ∀ p, ‖a p-b p‖ ≤ s.e p) : Cost s a b := by
  refine ⟨1+C,by positivity,fun p => ⟨?_,(h _).trans (le_add_of_nonneg_left (by norm_num)),?_⟩⟩
  · apply (norm_le_norm_sub_add (a p) (b p)).trans
    exact add_le_add ((k p).trans (s.small p)) (h _)
  exact (k p).trans (le_mul_of_one_le_left (s.pos _) (le_add_of_nonneg_right hC))

end Cost

def jetC : List Slot → Scalar → Scalar
  | [], f => f
  | i::w, f => D (axis i) (jetC w f)

theorem jetC_snoc (i : Slot) (w : List Slot) (f : Scalar) :
    jetC (w++[i]) f = jetC w (D (axis i) f) := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append,jetC,ih]

theorem jetC_regular {n k : ℕ} {f : Scalar} {x : Vec} (w : List Slot)
    (hf : ContDiffAt ℝ n f x) (hw : k+w.length ≤ n) : ContDiffAt ℝ k (jetC w f) x := by
  induction w generalizing k with
  | nil => exact hf.of_le (Nat.cast_le.mpr hw)
  | cons i w ih =>
    simp only [jetC]
    exact D_regular _ (ih (k:=k+1) (by simp at hw; omega)) (by simp)

theorem jetC_congr {f g : Scalar} {x : Vec} (w : List Slot) (h : f =ᶠ[𝓝 x] g) :
    jetC w f =ᶠ[𝓝 x] jetC w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    exact D_congr hy (axis i)

structure Close (s : Table P) (n : ℕ) (f g : P → Scalar) : Prop where
  first : ∀ p, ContDiffAt ℝ n (f p) (s.x p)
  second : ∀ p, ContDiffAt ℝ n (g p) (s.x p)
  bound : ∀ w : List Slot, w.length ≤ n →
    Cost s (fun p => jetC w (f p) (s.x p)) (fun p => jetC w (g p) (s.x p))

namespace Close

variable {n k : ℕ} {f g u v : P → Scalar}

theorem here (h : Close s n f g) : Cost s (fun p => f p (s.x p)) (fun p => g p (s.x p)) :=
  h.bound [] (Nat.zero_le _)

theorem of_le (h : Close s n f g) (hle : k ≤ n) : Close s k f g :=
  ⟨fun p => (h.first p).of_le (Nat.cast_le.mpr hle),
   fun p => (h.second p).of_le (Nat.cast_le.mpr hle),fun w hw => h.bound w (hw.trans hle)⟩

theorem der (h : Close s (n+1) f g) (i : Slot) :
    Close s n (fun p => D (axis i) (f p)) (fun p => D (axis i) (g p)) := by
  refine ⟨fun p => D_regular _ (h.first p) (by simp),fun p => D_regular _ (h.second p) (by simp),?_⟩
  intro w hw
  simpa only [jetC_snoc] using h.bound (w++[i]) (by simpa using hw)

theorem congr (h : Close s n f g) (hf : ∀ p, u p =ᶠ[𝓝 (s.x p)] f p)
    (hg : ∀ p, v p =ᶠ[𝓝 (s.x p)] g p) : Close s n u v := by
  refine ⟨fun p => (h.first p).congr_of_eventuallyEq (hf p),
    fun p => (h.second p).congr_of_eventuallyEq (hg p),?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  refine ⟨A,hA,?_⟩
  intro p
  simp only [(jetC_congr w (hf p)).self_of_nhds,(jetC_congr w (hg p)).self_of_nhds]
  exact ha p

theorem up (hf : ∀ p, ContDiffAt ℝ (↑(n+1:ℕ)) (f p) (s.x p))
    (hg : ∀ p, ContDiffAt ℝ (↑(n+1:ℕ)) (g p) (s.x p))
    (h0 : Cost s (fun p => f p (s.x p)) (fun p => g p (s.x p)))
    (hd : ∀ i : Slot, Close s n (fun p => D (axis i) (f p))
      (fun p => D (axis i) (g p))) : Close s (n+1) f g := by
  refine ⟨hf,hg,?_⟩
  intro w hw
  cases w using List.reverseRecOn with
  | nil => exact h0
  | append_singleton w i =>
    simp only [jetC_snoc]
    exact (hd i).bound _ (by simpa using hw)

theorem zero_order (hf : ∀ p, ContDiffAt ℝ 0 (f p) (s.x p))
    (hg : ∀ p, ContDiffAt ℝ 0 (g p) (s.x p))
    (h0 : Cost s (fun p => f p (s.x p)) (fun p => g p (s.x p))) :
    Close s 0 f g := by
  refine ⟨fun _ => by simpa using hf _,fun _ => by simpa using hg _,?_⟩
  intro w hw
  simp at hw
  subst w
  exact h0

private theorem near_diff {f : Scalar} {x : Vec} (h : ContDiffAt ℝ (↑(n+1:ℕ)) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

theorem add (h : Close s n f g) (k : Close s n u v) :
    Close s n (fun p x => f p x + u p x) (fun p x => g p x + v p x) := by
  induction n generalizing f g u v with
  | zero =>
    apply zero_order _ _ (h.here.add k.here)
    · exact fun p => by simpa using (h.first p).add (k.first p)
    exact fun p => by simpa using (h.second p).add (k.second p)
  | succ n ih =>
    refine up (fun p => (h.first p).add (k.first p)) (fun p => (h.second p).add (k.second p))
      (h.here.add k.here) (fun i => (ih (h.der i) (k.der i)).congr ?_ ?_)
    · intro p
      filter_upwards [near_diff (h.first p),near_diff (k.first p)] with x ha hb
      exact D_add _ ha hb
    intro p
    filter_upwards [near_diff (h.second p),near_diff (k.second p)] with x ha hb
    exact D_add _ ha hb

theorem mul (h : Close s n f g) (k : Close s n u v) :
    Close s n (fun p x => f p x * u p x) (fun p x => g p x * v p x) := by
  induction n generalizing f g u v with
  | zero =>
    apply zero_order _ _ (h.here.mul k.here)
    · exact fun p => by simpa using (h.first p).mul (k.first p)
    exact fun p => by simpa using (h.second p).mul (k.second p)
  | succ n ih =>
    refine up (fun p => (h.first p).mul (k.first p)) (fun p => (h.second p).mul (k.second p))
      (h.here.mul k.here) ?_
    intro i
    have hh := ih (h.der i) (k.of_le (Nat.le_succ _))
    have kk := ih (h.of_le (Nat.le_succ _)) (k.der i)
    apply (hh.add kk).congr
    · intro p
      filter_upwards [near_diff (h.first p),near_diff (k.first p)] with x ha hb
      exact D_product ha hb _
    intro p
    filter_upwards [near_diff (h.second p),near_diff (k.second p)] with x ha hb
    exact D_product ha hb _

theorem const (s : Table P) (n : ℕ) (c : ℂ) :
    Close s n (fun _ _ => c) (fun _ _ => c) := by
  induction n generalizing c with
  | zero =>
    exact zero_order (fun _ => contDiffAt_const) (fun _ => contDiffAt_const)
      (Cost.from_model (norm_nonneg c) (fun _ => le_rfl)
        (fun p => by simpa using s.pos p))
  | succ n ih =>
    refine up (fun _ => contDiffAt_const) (fun _ => contDiffAt_const)
      (Cost.from_model (norm_nonneg c) (fun _ => le_rfl)
        (fun p => by simpa using s.pos p)) ?_
    intro i
    exact (ih 0).congr (fun _ => Eventually.of_forall (D_const _ _))
      (fun _ => Eventually.of_forall (D_const _ _))

theorem neg (h : Close s n f g) : Close s n (fun p x => -f p x) (fun p x => -g p x) := by
  simpa using (const s n (-1)).mul h

theorem sub (h : Close s n f g) (k : Close s n u v) :
    Close s n (fun p x => f p x - u p x) (fun p x => g p x - v p x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} (J : Finset ι) {a b : ι → P → Scalar}
    (h : ∀ i ∈ J, Close s n (a i) (b i)) :
    Close s n (fun p x => ∑ i ∈ J, a i p x) (fun p x => ∑ i ∈ J, b i p x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using const s n 0
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Close
end Vacuum.Geometry.Spin.Spherical.Launch
