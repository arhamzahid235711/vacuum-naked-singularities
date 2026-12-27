module

public import Vacuum.Repair.Component

/-!
# Two-point estimates for the determinant-cleared constraints
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair

namespace Data

lemma Bound.zero (m : ℕ) (α d a : ℝ) : Bound m α d a 0 0 :=
  ⟨fun _ _ => Weighted.zero _ _ _ _, fun _ _ => Weighted.zero _ _ _ _⟩

@[simp] lemma self_sub (D : Data) : D-D = 0 := by
  apply Data.ext <;> intro i j <;> simp

structure Small (m : ℕ) (α a E : ℝ) (D : Data) : Prop where
  core : 0 < a
  size : E ≤ 1
  small : Bound m α 0 a E (D-flat)

variable {m : ℕ} {α a E d R : ℝ} {P : ℕ → Data} {D D' : Data}

lemma Small.nonneg (h : Small m α a E D) : 0 ≤ E := h.small.nonneg

lemma Small.regular (h : Small m α a E D) : Regular m D := by
  constructor
  · intro i j
    have hh := (h.small.g i j).regular.add (contDiff_const (c := eucl i j))
    simpa only [met_sub, met_flat, Pi.sub_apply, sub_add_cancel] using hh
  intro i j
  simpa using (h.small.K i j).regular

lemma Small.mono {E' : ℝ} (h : Small m α a E D) (h₁ : E ≤ E') (h₂ : E' ≤ 1) : Small m α a E' D :=
  ⟨h.core,h₂,h.small.mono h.core h₁⟩

def pair (D' D : Data) (n : ℕ) := if n = 0 then D' else D

def pairStage (h : Small m α a E D) (hd : 0 ≤ d) (hR : 0 ≤ R) : Stage m d where
  α := α
  a := a
  r := 0
  E := E
  incoming _ := R
  budget _ z := 0 ≤ z
  core := h.core
  weight := hd
  size := h.nonneg
  small := h.size
  nonneg _ := hR
  valid _ _ hz := hz

lemma bare_sample {S : Stage m d} (hr : S.r = 0)
    (hb : ∀ n, Bound m S.α 0 S.a S.E (P n - flat))
    (hh : ∀ n, Bound m S.α d S.a (S.incoming n) (P (n+1) - P n)) :
    Sample S P := by
  apply Components.sample
  constructor
  · intro i j
    refine ⟨fun n => (hb n).g i j,?_,by simp [hr],?_,?_⟩
    · intro n
      rw [add_zero, met_sub, met_sub, sub_sub_sub_cancel_right]
      exact (hh n).g i j
    · intro w hw he; omega
    · intro w hw he; omega
  intro i j
  refine ⟨?_,fun n => (hh n).K i j,by simp [hr],?_,?_⟩
  · intro n
    simpa using (hb n).K i j
  · intro w hw he; omega
  · intro w hw he; omega

lemma Small.pair_sample (h : Small m α a E D) (h' : Small m α a E D')
    (hd : 0 ≤ d) (hΔ : Bound m α d a R (D-D')) :
    Sample (pairStage h hd hΔ.nonneg) (pair D' D) := by
  apply bare_sample rfl
  · intro n
    by_cases hn : n = 0
    · subst n
      exact h'.small
    simp only [pair, ite_eq_right hn]
    exact h.small
  intro n
  change Bound m α d a R (pair D' D (n+1) - pair D' D n)
  by_cases hn : n = 0
  · subst n
    exact hΔ
  simp [pair, hn]
  exact (Bound.zero _ _ _ _).mono h.core hΔ.nonneg

theorem Small.nonlinear_lip (h : Small m α a E D) (h' : Small m α a E D')
    (hd : 0 ≤ d) (hΔ : Bound m α d a R (D-D')) :
    Potential.Bound m α (d+2) a (nonlinearCost m d * E * R)
      (D.nonlinear - D'.nonlinear) :=
  (h.pair_sample h' hd hΔ).nonlinear.delta 0

theorem Small.linear_lip (h : Small m α a E D) (h' : Small m α a E D')
    (hd : 0 ≤ d) (hΔ : Bound m α d a R (D-D')) :
    Potential.Bound m α (d+2) a (linearCost m d * R) (D.linear - D'.linear) :=
  (h.pair_sample h' hd hΔ).linear.delta 0

theorem Small.cleared_lip (h : Small m α a E D) (h' : Small m α a E D')
    (hd : 0 ≤ d) (hΔ : Bound m α d a R (D-D')) :
    Potential.Bound m α (d+2) a ((linearCost m d + nonlinearCost m d) * R)
      (D.cleared - D'.cleared) := by
  rw [cleared, cleared, add_sub_add_comm, add_mul]
  have hh := h.nonlinear_lip h' hd hΔ
  have hh' := (one_pos.trans_le (nonlinearCost_ge m d)).le
  exact (h.linear_lip h' hd hΔ).add (hh.mono h.core
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh' h.size) hΔ.nonneg))

theorem Small.cleared_size (h : Small m α a E D) :
    Potential.Bound m α 2 a ((linearCost m 0 + nonlinearCost m 0) * E) D.cleared := by
  have hh := h.pair_sample h (d := 0) le_rfl
    (R := 0) (by rw [self_sub]; exact Bound.zero _ _ _ _)
  have H : Potential.Bound m α 2 a (linearCost m 0 * E + nonlinearCost m 0 * E^2) D.cleared :=
    (hh.linear.base 0).add (hh.nonlinear.base 0)
  refine H.mono h.core ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by nlinarith [h.nonneg,h.size] : E^2 ≤ E)
    (one_pos.trans_le (nonlinearCost_ge _ _)).le) _

end Data
end Vacuum.Repair
