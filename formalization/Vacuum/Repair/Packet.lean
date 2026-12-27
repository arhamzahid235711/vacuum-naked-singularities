module

public import Vacuum.Repair.Nonlinear

/-!
# Gathering scalar and vector estimates without changing uniformity
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

lemma common_bound {P : ℝ → Prop} {Q : Index → ℝ → Prop}
    (hp : ∃ C, P C) (hq : ∀ i, ∃ C, Q i C) (hP : ∀ C D, C ≤ D → P C → P D)
    (hQ : ∀ i C D, C ≤ D → Q i C → Q i D) :
    ∃ C ≥ (1:ℝ), P C ∧ ∀ i, Q i C := by
  obtain ⟨B,hB⟩ := hp
  choose A hA using hq
  let L := ∑ i, |A i|
  have hl : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨1 + |B| + L,by linarith [abs_nonneg B],hP _ _ ?_ hB, fun i => hQ i _ _ ?_ (hA i)⟩
  · linarith [le_abs_self B]
  have hi : |A i| ≤ L := Finset.single_le_sum (f := fun j => |A j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (A i),abs_nonneg B]

namespace Potential

def prolong (w : Word) := applies (jet w)

def Smooth (U : Potential) :=
  ContDiff ℝ ∞ (scalar U) ∧ ∀ i, ContDiff ℝ ∞ (vector U i)

lemma Smooth.regular {U : Potential} (h : Smooth U) (m : ℕ) : Regular m U :=
  ⟨contDiff_infty.mp h.1 m, fun i => contDiff_infty.mp (h.2 i) m⟩

end Potential

variable {m : ℕ} {d : ℝ}

structure Packet (S : Stage m d) (b C A : ℝ) (U : ℕ → Potential) : Prop where
  scalar : Variation S b C A (fun n => Potential.scalar (U n))
  vector : ∀ i, Variation S b C A (fun n => Potential.vector (U n) i)

namespace Packet

variable {S : Stage m d} {b C A : ℝ} {U : ℕ → Potential}

lemma base (h : Packet S b C A U) (n : ℕ) : Potential.Bound m S.α b S.a C (U n) :=
  ⟨h.scalar.base n,fun i => (h.vector i).base n⟩

lemma delta (h : Packet S b C A U) (n : ℕ) :
    Potential.Bound m S.α (d+b) S.a (A*S.incoming n) (U (n+1) - U n) :=
  ⟨h.scalar.delta n,fun i => (h.vector i).delta n⟩

lemma smooth (h : Packet S b C A U) (hr : 0 < S.r) (n : ℕ) :
    Potential.Smooth (U n) :=
  ⟨(h.scalar.lower hr).smooth n,fun i => ((h.vector i).lower hr).smooth n⟩

lemma top (h : Packet S b C A U) (w : Word) (hw : 0 < w.length) (he : w.length = S.r) :
    ∃ B ≥ (1:ℝ), ∀ n z, S.budget n z →
      Potential.Bound m S.α (d+b) S.a (B+A*z) (Potential.prolong w (U n)) := by
  obtain ⟨B,hB,hF,hG⟩ := common_bound (h.scalar.top w hw he)
    (fun i => (h.vector i).top w hw he)
    (fun _ _ hle h' n z hz => (h' n z hz).mono S.core (add_le_add_left hle _))
    (fun _ _ _ hle h' n z hz => (h' n z hz).mono S.core (add_le_add_left hle _))
  exact ⟨B,hB,fun n z hz => ⟨hF n z hz,fun i => hG i n z hz⟩⟩

end Packet

lemma gather {p q : ℕ} {b : ℝ} {F : Data → Potential}
    (hs : Degree m d b p q (fun D => Potential.scalar (F D)))
    (hv : ∀ i, Degree m d b p q (fun D => Potential.vector (F D) i)) :
    ∃ C ≥ (1:ℝ), ∀ (S : Stage m d) (P : ℕ → Data), Sample S P →
      Packet S b (C*S.E^p) (C*S.E^q) (fun n => F (P n)) := by
  obtain ⟨C,hC,hF,hG⟩ := common_bound hs hv
    (fun B C hle h => ⟨h.1.trans hle,fun S P hP => (h.2 S P hP).mono
      (mul_le_mul_of_nonneg_right hle (pow_nonneg S.size _))
      (mul_le_mul_of_nonneg_right hle (pow_nonneg S.size _))⟩)
    (fun i B C hle h => ⟨h.1.trans hle,fun S P hP => (h.2 S P hP).mono
      (mul_le_mul_of_nonneg_right hle (pow_nonneg S.size _))
      (mul_le_mul_of_nonneg_right hle (pow_nonneg S.size _))⟩)
  exact ⟨C,hC,fun S P hP => ⟨hF.2 S P hP,fun i => (hG i).2 S P hP⟩⟩

def nonlinearCost (m : ℕ) (d : ℝ) : ℝ :=
  (gather (F := Data.nonlinear) (Degree.scalar m d) (Degree.vector m d)).choose

def linearCost (m : ℕ) (d : ℝ) : ℝ :=
  (gather (F := Data.linear) (Degree.linScalar m d) (Degree.linVector m d)).choose

lemma nonlinearCost_ge (m : ℕ) (d : ℝ) : 1 ≤ nonlinearCost m d :=
  (gather (F := Data.nonlinear) (Degree.scalar m d) (Degree.vector m d)).choose_spec.1

lemma linearCost_ge (m : ℕ) (d : ℝ) : 1 ≤ linearCost m d :=
  (gather (F := Data.linear) (Degree.linScalar m d) (Degree.linVector m d)).choose_spec.1

theorem Sample.nonlinear {S : Stage m d} {P : ℕ → Data} (h : Sample S P) :
    Packet S 2 (nonlinearCost m d * S.E^2) (nonlinearCost m d * S.E)
      (fun n => (P n).nonlinear) := by
  have hh := (gather (F := Data.nonlinear) (Degree.scalar m d)
    (Degree.vector m d)).choose_spec.2 S P h
  rw [pow_one] at hh
  exact hh

theorem Sample.linear {S : Stage m d} {P : ℕ → Data} (h : Sample S P) :
    Packet S 2 (linearCost m d * S.E) (linearCost m d) (fun n => (P n).linear) := by
  have hh := (gather (F := Data.linear) (Degree.linScalar m d)
    (Degree.linVector m d)).choose_spec.2 S P h
  rw [pow_one, pow_zero, mul_one] at hh
  exact hh

end Vacuum.Repair
