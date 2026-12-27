module

public import Vacuum.Geometry.Evolved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coupling the front channels to the exact signed hierarchy.
All right hand sides are actual measurements of the smooth evolution.
No independent clock bound, angular fraction of incoming flux,
outer graph integral, or scale gain is supplied. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.Evolved

open Calc Set Round Shell

variable {n N : ℕ} {c B η A D : ℝ} {H J : ℕ → Side}

def cost (n N : ℕ) (c η B : ℝ) (H J : ℕ → Side) :=
  (Finset.range (N+1)).sup' (by simp)
    (fun i => sheetCost (H i) (J i) n (-c) (1/5) η B)

theorem charge : Full n N c η B H J (cost n N c η B H J) :=
  fun _ hi => Finset.le_sup' (s:=Finset.range (N+1))
    (fun j => sheetCost (H j) (J j) n (-c) (1/5) η B)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))

theorem cost_le (h : Full n N c η B H J D) : cost n N c η B H J ≤ D :=
  Finset.sup'_le _ _ (fun i hi => h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

theorem satisfied (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J D}, Evolved n N c B η H J →
      B ≤ δ → η ≤ δ → Full n N c η B H J D →
      Satisfied n N c (K*D) H ∧
      ∀ i ≤ N, Paid n (-c) (1/5) (H i) (K*D) := by
  obtain ⟨ρ,K,hρ,hK,hk⟩ := signed_frame (n:=n) (by omega)
  obtain ⟨δ,L,hδ,hL,hl⟩ := exterior_chain hn C
  refine ⟨min δ (min 1 ρ),K+L,lt_min hδ (lt_min one_pos hρ),by positivity,?_⟩
  intro N c B η H J D g hb he hd
  obtain ⟨hb',hb''⟩ := le_min_iff.mp (le_min_iff.mp hb).2
  have hb₀ := (g.step 0 (Nat.zero_le _)).pos
  have ht : B^2 ≤ ρ := by nlinarith
  have hp (i : ℕ) (hi : i ≤ N) : Paid n (-c) (1/5) (H i) ((K+L)*D) := by
    apply (hk (g.step i hi) g.core.nonneg ht (g.first.sphere i hi)).mono
    exact mul_le_mul (le_add_of_nonneg_right hL) (hd i hi)
      (g.step i hi).cost_pos (by positivity)
  refine ⟨fun i hi => ?_,hp⟩
  have hm := hl g.toGeometricChain (he.trans (min_le_left ..)) (hb.trans (min_le_left ..)) i hi
  have hs : L*(η^2+B^4) ≤ (K+L)*D :=
    mul_le_mul (le_add_of_nonneg_left hK) (g.base_cost hd) (by positivity) (by positivity)
  exact ⟨(hp i hi).clock.nonaffinity,hm.traces.1.trans hs,hm.traces.2.trans hs⟩

theorem assembled (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J}, Evolved n N c B η H J →
      B ≤ δ → η ≤ δ →
      let A := K * cost n N c η B H J
      (∀ i ≤ N, Paid n (-c) (1/5) (H i) A) ∧
      ∃ Q R : ℕ → Front.Piece n, Front.PhysicalChain Q R N A B ∧
        ∀ t : Front.Channel, ∀ i ≤ N,
          t.field (Q i) = FrontData.component t (H i).M (H i).E := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := satisfied hn C
  obtain ⟨L,hL,hl⟩ := FrontData.first n
  refine ⟨δ,K+L,hδ,by positivity,?_⟩
  intro N c B η H J g hb he
  let D := cost n N c η B H J
  have hd : Full n N c η B H J D := charge
  have hz := g.base_cost hd
  have hd' : 0 ≤ D := (show 0 ≤ η^2+B^4 by positivity).trans hz
  have hm : K*D ≤ (K+L)*D := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hd'
  have hs : L*η^2 ≤ (K+L)*D := mul_le_mul (le_add_of_nonneg_left hK)
    ((le_add_of_nonneg_right (by positivity)).trans hz) (sq_nonneg _) (by positivity)
  obtain ⟨h,p⟩ := hk g hb he hd
  have j := (hk g.reverse hb he hd.swap).1
  have hη := (g.step 0 (Nat.zero_le _)).small
  refine ⟨fun i hi => (p i hi).mono hm,g.build h,g.reverse.build j,?_,
    fun t _ hi => g.field h t hi⟩
  exact ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨hm,hm⟩,fun i _ => g.aligned h j i,
    fun _ hi => g.linked h hi,fun t =>
      ⟨(hl (q:=g.build h 0) (g.primed h) hη t).trans hs,
        (hl (q:=g.reverse.build j 0) (g.reverse.primed j) hη t).trans hs⟩⟩

end Vacuum.Geometry.Spin.Spherical.Launch.Evolved
