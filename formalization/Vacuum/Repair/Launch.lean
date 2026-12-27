module

public import Vacuum.Repair.Mesh

/-!
# Uniform bootstrap and propagation of every higher derivative on a fixed time slab
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {m p : ℕ} {R r T M : ℝ} {U : Field ι}

namespace Law
variable (L : Law ι r)

def smallness (m : ℕ) (R T : ℝ) :=
  min r 1 / ((1+embedding R) * L.factor m R 1 T)

theorem smallness_pos (m : ℕ) (R T : ℝ) : 0 < L.smallness m R T :=
  div_pos (lt_min L.radius one_pos)
    (mul_pos (add_pos_of_pos_of_nonneg one_pos (embedding_nonneg R)) (L.factor_positive _ _ _ _))

end Law

structure Launch (L : Law ι r) (m : ℕ) (R T : ℝ) (U : Field ι) : Prop where
  order : 7 ≤ m
  space : 0 < R
  time : 0 < T
  initial : Slice R U
  small : size m U ≤ L.smallness m R T

namespace Launch
variable {L : Law ι r} (H : Launch L m R T U) {μ : Mesh} {n : ℕ}

include H

lemma embedded {t : ℝ} (ht : t ≤ T) :
    embedding R * (L.factor m R 1 t * size m U) ≤ min r 1 := by
  rw [← mul_assoc]
  have h := (le_div_iff₀ (mul_pos (add_pos_of_pos_of_nonneg one_pos (embedding_nonneg R))
    (L.factor_positive m R 1 T))).mp H.small
  rw [mul_comm (size m U)] at h
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (le_add_of_nonneg_left zero_le_one) (L.factor_bound _ _ _ ht)
    (L.factor_positive _ _ _ _).le
    (add_nonneg zero_le_one (embedding_nonneg _))) (size_nonneg _ _)

theorem propagates (hn : μ.time n ≤ T) :
    Slice R (L.path R U μ n) ∧
    size m (L.path R U μ n) ≤ L.factor m R 1 (μ.time n) * size m U := by
  induction n with
  | zero =>
    rw [μ.time_zero,L.factor_zero,one_mul,L.path_zero]
    exact ⟨H.initial,le_rfl⟩
  | succ n ih =>
    obtain ⟨hs,hb⟩ := ih (μ.decrease hn)
    have hm := H.order
    have he := (mul_le_mul_of_nonneg_left hb (embedding_nonneg R)).trans
      (H.embedded (μ.decrease hn))
    have hr (x) := (hs.values H.space (m := m) (by omega) x).trans (he.trans (min_le_left _ _))
    have hl (w : Word) (hw : w.length+3 ≤ m) (i : ι) (x) :=
      (hs.sup H.space w (m := m) (by omega) i x).trans (he.trans (min_le_right _ _))
    refine ⟨L.update_slice H.space hs hr _ _,?_⟩
    exact (L.progress hm H.space μ hs hr hl).trans
      (μ.growth (L.rate_nonneg _ _ _) (size_nonneg _ _) n hb)

lemma slice (hn : μ.time n ≤ T) : Slice R (L.path R U μ n) := (H.propagates hn).1

theorem bounded (hn : μ.time n ≤ T) :
    size m (L.path R U μ n) ≤ L.factor m R 1 T * size m U :=
  (H.propagates hn).2.trans (mul_le_mul_of_nonneg_right
    (L.factor_bound _ _ _ hn) (size_nonneg _ _))

lemma values (hn : μ.time n ≤ T) (x : Space) : ‖atPoint (L.path R U μ n) x‖ ≤ r := by
  have hm := H.order
  exact ((H.slice hn).values H.space (m := m) (by omega) x).trans
    ((mul_le_mul_of_nonneg_left (H.bounded hn) (embedding_nonneg _)).trans
      ((H.embedded le_rfl).trans (min_le_left _ _)))

lemma higher_step (hp : 7 ≤ p) (hl : ∀ (μ : Mesh) n, μ.time n ≤ T →
    size p (L.path R U μ n) ≤ M) (hn : μ.time n ≤ T) :
    size (p+1) (L.path R U μ n) ≤
      L.factor (p+1) R (embedding R*M) (μ.time n) * size (p+1) U := by
  induction n with
  | zero => rw [μ.time_zero,L.factor_zero,one_mul,L.path_zero]
  | succ n ih =>
    have hn' := μ.decrease hn
    have hs := H.slice hn'
    have hh (w : Word) (hw : w.length+3 ≤ p+1) (i : ι) (x) :=
      (hs.sup H.space w (m := p) (by omega) i x).trans
        (mul_le_mul_of_nonneg_left (hl μ n hn') (embedding_nonneg _))
    exact (L.progress (m := p+1) (by omega) H.space μ hs (H.values hn') hh).trans
      (μ.growth (L.rate_nonneg _ _ _) (size_nonneg _ _) n (ih hn'))

theorem higher (p : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ (μ : Mesh) n, μ.time n ≤ T → size p (L.path R U μ n) ≤ A := by
  have hb (j : ℕ) (hj : j ≤ m) :
      ∃ A ≥ (0:ℝ), ∀ (μ : Mesh) n, μ.time n ≤ T → size j (L.path R U μ n) ≤ A :=
    ⟨_,mul_nonneg (L.factor_positive m R 1 T).le (size_nonneg m U),
      fun _ _ hn => (size_mono _ hj).trans (H.bounded hn)⟩
  induction p with
  | zero => exact hb 0 (Nat.zero_le _)
  | succ p ih =>
    by_cases hj : p+1 ≤ m
    · exact hb _ hj
    have hp : 7 ≤ p := by have := H.order; omega
    obtain ⟨A,_,ha⟩ := ih
    refine ⟨_,mul_nonneg (L.factor_positive (p+1) R (embedding R*A) T).le
      (size_nonneg (p+1) U),fun μ n hn => ?_⟩
    exact (H.higher_step hp ha hn).trans
      (mul_le_mul_of_nonneg_right (L.factor_bound _ _ _ hn) (size_nonneg _ _))

theorem jets (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ (μ : Mesh) n, μ.time n ≤ T → ∀ i x, |jet w (L.path R U μ n i) x| ≤ A := by
  obtain ⟨C,hC,h⟩ := H.higher (w.length+2)
  exact ⟨_,mul_nonneg (embedding_nonneg R) hC,fun μ n hn i x =>
    ((H.slice hn).sup H.space w le_rfl i x).trans
      (mul_le_mul_of_nonneg_left (h μ n hn) (embedding_nonneg R))⟩

end Launch

end Wave
end Vacuum.Repair
