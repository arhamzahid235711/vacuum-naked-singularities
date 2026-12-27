module

public import Vacuum.Repair.BandRecovery

/-!
# The finite conformal region on a single spatial chart, with classical input and top-order energy
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι : Type} [Fintype ι] {m : ℕ} {R S a M ℓ e c : ℝ}
    {D E : Wave.Field ι} {Y : Column (Slot ι)} {Q : Equation ι}
    {P : Event × Inputs ι → Prop}

omit [Fintype ι] in
lemma initial_classical (hd : classicalBall (m+1) R e D) (he : classicalBall m R e E) :
    classicalBall m R e (initialJet D E) := by
  intro x hx
  rintro ⟨i,_|(_|k)⟩
  · exact ⟨(hd x hx i).1,(hd x hx i).2.drop⟩
  · exact he x hx i
  exact ⟨(((hd x hx i).1.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const),
    (hd x hx i).2.diff k⟩

namespace Equation

structure Evolution (Q : Equation ι) (P : Event × Inputs ι → Prop) (m : ℕ)
    (R S a ℓ c M : ℝ) (D E : Wave.Field ι) (Y : Column (Slot ι)) : Prop where
  whole : (Q.system.truncated R).Whole
    (restrictTest (Q.admitted P) R) m ℓ c M (Quasi.band a S) Y
  consistent : Q.Consistent (region a S R) Y
  solution : Q.Solution (region a S R) (unknown Y)
  initial : ∀ x, ‖x‖ < R → ∀ i,
    unknown Y i (0,x) = D i x ∧ td (unknown Y i) (0,x) = E i x
  within : ∀ z ∈ region a S R, P (z,arguments (unknown Y) z)

theorem recover (hr : 0 < R) (hs : 0 ≤ S) (ha : 0 < a)
    (h : (Q.system.truncated R).Whole (restrictTest (Q.admitted P) R) m ℓ c M (Quasi.band a S) Y)
    (hi : sliceAt Y 0 = compactMap R Q.setup (initialJet D E)) :
    Q.Evolution P m R S a ℓ c M D E Y := by
  obtain ⟨ht,hv⟩ := (from_whole h hr).full_consistent ha hs hr hi
  exact ⟨h,ht,ht.solution,hv,band_guard ht h⟩

theorem finite (hr : 0 < R) (hs : 0 ≤ S) (hm : 7 ≤ m)
    (h : ∀ p ∈ boxSet S (2*R), Q.Background p)
    (hp : ∀ p ∈ boxSet S (2*R), ∀ᶠ w in 𝓝 (p,(0 : Inputs ι)), P w) :
    ∃ ℓ > (0:ℝ), ∃ c > (0:ℝ), ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ C > (0:ℝ),
      ∀ ε > (0:ℝ), ε ≤ b → ∀ D E : Wave.Field ι,
        classicalBall (m+1) (2*R) ε D → classicalBall m (2*R) ε E →
        ∃ Y, Q.Evolution P m R S a ℓ c (C*ε) D E Y := by
  obtain ⟨r,hr',c,hc,go⟩ := (Quasi.localize hr
    (fun p hq => (h p hq).lawful) (P:=Q.admitted P)
    (fun p hq => (h p hq).admitted (hp p hq))).finite hm hs
  obtain ⟨d,hd,K,hK,hk⟩ := preparation hr hm (f:=Q.setup)
    (fun p hq => (h p (contains_box hr hs hq)).setup)
  let ℓ := min d r
  have hℓ : 0 < ℓ := lt_min hd hr'
  obtain ⟨a,ha,b,hb,A,hA,hg⟩ := go ℓ hℓ (min_le_right ..)
  refine ⟨ℓ,hℓ,c,hc,a,ha,min d (b/K),lt_min hd (div_pos hb hK),A*K,mul_pos hA hK,
    fun ε he he' D E hD hE => ?_⟩
  have ht := hk ℓ hℓ (min_le_left ..) ε he (he'.trans (min_le_left ..)) _
    (initial_classical hD hE)
  obtain ⟨Y,hY,hi⟩ := hg _ (mul_pos hK he)
    (by rw [mul_comm]; exact (le_div_iff₀ hK).mp (he'.trans (min_le_right ..))) _ ht
  rw [mul_assoc]
  exact ⟨Y,recover hr hs ha hY hi⟩

end Equation
end LocalWave
end Vacuum.Repair

