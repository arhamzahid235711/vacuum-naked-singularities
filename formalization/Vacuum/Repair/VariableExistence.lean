module

public import Vacuum.Repair.TimeJoin

/-!
# Finite-time smooth existence from small data for a variable symmetric quasilinear system
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {m : ℕ} {a ℓ b e c C S R : ℝ}
    {Q : Quasi ι} {P : Base ι → Prop} {D : Wave.Field ι}

namespace Quasi

theorem UniformStep.repeat (h : Q.UniformStep P m S ℓ c a b C)
    (ha : 0 < a) (hc : 0 ≤ c) (hC : 0 < C) (hS : 0 ≤ S)
    (hD : Profile m ℓ e D) (he : 0 < e) (n : ℕ)
    (ht : (n:ℝ)*a ≤ S+a) (hb : (1+C)^n * e ≤ b) :
    ∃ Y, Q.Whole P m ℓ c ((1+C)^(n+1)*e) (band a ((n:ℝ)*a)) Y ∧ sliceAt Y 0 = D := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul] at hb
    obtain ⟨Y,hY,h₀⟩ := h 0 ⟨le_rfl,hS⟩ e he hb D hD
    simp only [zero_add,pow_one,Nat.cast_zero,zero_mul]
    refine ⟨Y,(hY.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he.le)).restrict
      ?_,h₀⟩
    intro t ht
    change |t-0| < 2*a
    simp only [band,mem_Ioo] at ht
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  | succ n ih =>
    have h₀ : 0 ≤ (n:ℝ)*a := by positivity
    have h₁ : (n:ℝ)*a ≤ S := by
      rw [Nat.cast_succ,add_mul,one_mul] at ht
      exact le_of_add_le_add_right ht
    have h₂ : 1 ≤ 1+C := le_add_of_nonneg_right hC.le
    obtain ⟨Y,hY,hinit⟩ := ih (by linarith)
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ (Nat.le_succ n)) he.le).trans hb)
    have hz : (n:ℝ)*a ∈ band a ((n:ℝ)*a) := ⟨by linarith,by linarith⟩
    obtain ⟨Z,hZ,h₀'⟩ := h _ ⟨h₀,h₁⟩ _ (by positivity) hb _ (hY.estimate _ hz)
    have he' : (1+C)^(n+1)*e ≤ (1+C)^(n.succ+1)*e :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ (by omega)) he.le
    have hz' : C * ((1+C)^n.succ*e) ≤ (1+C)^(n.succ+1)*e := by
      rw [pow_succ _ n.succ,mul_comm _ (1+C),mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    obtain ⟨hu,hi⟩ := (hY.mono he').join (hZ.mono hz') ha h₀ hc h₀'
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨_,hu,hi.trans hinit⟩

theorem Localized.finite (h : Q.Localized P S R) (hm : 7 ≤ m) (hs : 0 ≤ S) :
    ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∀ ℓ, 0 < ℓ → ℓ ≤ r →
      ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∃ A > (0:ℝ),
        ∀ e > (0:ℝ), e ≤ δ → ∀ D, Profile m ℓ e D →
          ∃ Y, Q.Whole P m ℓ c (A*e) (band a S) Y ∧ sliceAt Y 0 = D := by
  obtain ⟨b,hb,c,hc,C,hC,go⟩ := h.step hm
  refine ⟨b,hb,c,hc,fun ℓ hℓ hl => ?_⟩
  obtain ⟨a,ha,h₀⟩ := go ℓ hℓ hl
  let n := ⌊S/a⌋₊+1
  have ht : (n:ℝ)*a ≤ S+a := by
    have hh := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs ha.le))
    simp only [n,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add_left hh a
  have hh : S < (n:ℝ)*a := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (S/a))
  refine ⟨a,ha,b/(1+C)^n,by positivity,(1+C)^(n+1),by positivity,fun e he he' D hD => ?_⟩
  obtain ⟨Y,hY,hi⟩ := h₀.repeat ha hc.le hC hs hD he n ht
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp he')
  exact ⟨Y,hY.restrict (Ioo_subset_Ioo le_rfl (by linarith)),hi⟩

end Quasi
end LocalWave
end Vacuum.Repair
