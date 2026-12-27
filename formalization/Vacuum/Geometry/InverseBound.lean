module

public import Vacuum.Geometry.InverseExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Inverse estimates with any of the admissible component weights. The
constants can even be chosen before the particular weights. Both
signs of the normalized annulus are covered.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Inverse

open Set Shell Complex

def total (w : ℕ → ℝ) (n : ℕ) (Y : Input) (x : Vec) :=
  ∑ J ∈ through n, ∑ r : Fin 5, w r.val * normSq (slot J r Y x)

def graded (n h : ℕ) (Y : Input) (x : Vec) :=
  ∑ J ∈ through n, ∑ r : Fin 5, (x 0^2)^(h-r.val) * normSq (slot J r Y x)

variable {K : Set Vec} {x : Vec} {w : ℕ → ℝ} {n h : ℕ} {J : Index}
    {I : List Slot} {f : Family Input}

theorem graded_nonneg (n h : ℕ) (Y : Input) (x : Vec) : 0 ≤ graded n h Y x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (normSq_nonneg _)

theorem graded_estimate (hf : Raw n h f) (hc : IsCompact K) (hk : K ⊆ patch) :
    Budget (test n) K (graded n h) f := by
  apply Span.budget hf hc hk (graded_nonneg n h)
  rintro _ ⟨J,r,hj,rfl⟩ Y x
  simp only [weight,U,normSq_mul,map_pow,normSq_ofReal,← sq]
  have hn (J : Index) (r : Fin 5) :
      0 ≤ (x 0^2)^(h-r.val) * normSq (slot J r Y x) :=
    mul_nonneg (by positivity) (normSq_nonneg _)
  exact (Finset.single_le_sum
    (f:=fun i : Fin 5 => (x 0^2)^(h-i.val) * normSq (slot J i Y x))
    (fun i _ => hn J i) (Finset.mem_univ r)).trans
    (Finset.single_le_sum
      (f:=fun L => ∑ i : Fin 5, (x 0^2)^(h-i.val) * normSq (slot L i Y x))
      (fun L _ => Finset.sum_nonneg fun i _ => hn L i) hj)

theorem graded_le (n h : ℕ) (Y : Input) (hx : Annular x) (hw : Allowed (x 0/x 1) w) :
    w h * graded n h Y x ≤ 4^h * total w n Y x := by
  simp only [graded,total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J _
  apply Finset.sum_le_sum
  intro r _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw.leak hx.scale hx.band h r.val) (normSq_nonneg _)

theorem weighted (hf : Raw n h f) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → test n Y x → Annular x →
      ∀ w, Allowed (x 0/x 1) w →
      w h * normSq (f Y x) ≤ C * total w n Y x := by
  obtain ⟨C,hC,he⟩ := graded_estimate hf hc hk
  refine ⟨C*4^h,by positivity,fun Y x hx hr ha w hw => ?_⟩
  apply (mul_le_mul_of_nonneg_left (he Y x hx hr) (hw.nonneg h)).trans
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (graded_le n h Y ha hw) hC

theorem component (n : ℕ) (r : Fin 5) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → test n Y x → Annular x →
      ∀ w, Allowed (x 0/x 1) w →
      w r.val * sumSq n (fun y => Y y r) x ≤ C * total w n Y x := by
  have ht (I : List Slot) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → test n Y x →
      Annular x → ∀ w, Allowed (x 0/x 1) w → I.length ≤ n →
      w r.val * normSq (iter I (fun y => Y y r) x) ≤ C * total w n Y x := by
    by_cases hi : I.length ≤ n
    · obtain ⟨C,hC,he⟩ := weighted (filtration_le r hi) hc hk
      exact ⟨C,hC,fun Y x hx hr ha w hw _ => he Y x hx hr ha w hw⟩
    · exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ hh => (hi hh).elim⟩
  choose C hC he using ht
  refine ⟨∑ I ∈ bundle n, C I,Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro Y x hx hr ha w hw
  rw [sumSq,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun I hi => he I Y x hx hr ha w hw ((mem_bundle n I).mp hi)

theorem backward (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → ContDiffAt ℝ n Y x → Annular x →
      ∀ w, Allowed (x 0/x 1) w →
      packInputs.total w n Y x ≤ C * total w n Y x := by
  choose C hC he using fun r => component n r hc hk
  refine ⟨∑ r, C r,Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro Y x hx hr ha w hw
  rw [Inputs.total,Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ => he r Y x hx hr ha w hw

end Vacuum.Geometry.Spin.Spherical.Calc.Inverse
