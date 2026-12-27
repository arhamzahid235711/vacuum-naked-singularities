module

public import Vacuum.Repair.MetricJets

/-!
# Uniform reduced evolution and localized Lipschitz dependence from uncut local data
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def GapData (m : ℕ) (R d : ℝ) (A B : Data) :=
  ∀ x, ‖x‖ < R → JetDifference m d (sample A) (sample B) x

structure Evolution {r : ℝ} (H : Band harmonic r) (m : ℕ) (T R τ b δ C : ℝ)
    (Y : Data → Column Entry) : Prop where
  radius : 0 < δ
  cost : 0 < C
  launch : ∀ e ≥ 0, e ≤ δ → ∀ A, LocalData (m+7) R e A →
    Evolved H T R (start (cut R A)) (Y A) ∧
    ∀ z ∈ cyl T 0 R, Mixed (m+3) (C*e) (Y A) z
  continuity : ∀ A B, LocalData (m+7) R δ A → LocalData (m+7) R δ B →
    ∀ d ≥ 0, GapData (m+7) R d A B →
    ∀ z : Event, |z.1| ≤ τ → ‖z.2‖ ≤ b → MixedGap m (C*d) (Y A) (Y B) z

variable {m : ℕ} {T R τ b r δ C e : ℝ} {H₀ : Band harmonic r}
    {Y : Data → Column Entry} {A : Data}

lemma LocalData.mono (h : LocalData m R e A) (he : e ≤ δ) : LocalData m R δ A :=
  ⟨h.smooth,fun x hx i w hw => (h.bound x hx i w hw).trans he⟩

lemma cut_gap (hr : 0 < R) {d : ℝ} {B : Data} (h : GapData m R d A B)
    {x : Space} (hx : ‖x‖ < R) : JetDifference m d (cut R A) (cut R B) x := by
  intro i w hw
  rw [cut_jet hr A hx,cut_jet hr B hx]
  exact h x hx i w hw

theorem evolution (B : Band harmonic r) (hm : 2 ≤ m) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b + 2*τ < R) (hT : τ < T) :
    ∃ δ C Y, Evolution B m T R τ b δ C Y := by
  obtain ⟨s,K,hk⟩ := start_control (m+6)
  obtain ⟨a,ha,c,hc,V,hv,hd⟩ := B.cauchy hm hb hτ hR hT
  have hr : 0 < R := by linarith
  let D := 1+cutPrice (m+7) R
  have ht := cutPrice_pos (m+7) R
  have hD : 1 ≤ D := le_add_of_nonneg_right ht.le
  have hD' := zero_lt_one.trans_le hD
  have hK := hk.constant
  let δ := min s (a/K)/D
  have hδ : 0 < δ := div_pos (lt_min hk.radius (div_pos ha hK)) hD'
  have he' {e} (he : e ≤ δ) : D*e ≤ s ∧ K*(D*e) ≤ a := by
    rw [mul_comm D,mul_comm K]
    exact ⟨((le_div_iff₀ hD').mp he).trans (min_le_left ..),
      (le_div_iff₀ hK).mp (((le_div_iff₀ hD').mp he).trans (min_le_right ..))⟩
  have hs {e A} (he : 0 ≤ e) (h : LocalData (m+7) R e A) :
      SmallSlice (m+7) (2*R) (D*e) (cut R A) :=
    (h.small hr he).weaken le_rfl
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he)
  refine ⟨δ,c*(K*D),fun A => V (start (cut R A)),hδ,by positivity,?_,?_⟩
  · intro e he he₁ A h
    obtain ⟨he₂,he₃⟩ := he' he₁
    simp only [mul_assoc]
    exact hv _ (by positivity) he₃ _ (hk.size (by positivity) he₂ (hs he h))
  intro A W h k d h₀ hg
  obtain ⟨h₁,h₂⟩ := he' (e:=δ) le_rfl
  have hu := hs hδ.le h
  have hw := hs hδ.le k
  have hj : K*d ≤ K*D*d :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le hD) h₀
  rw [mul_assoc]
  exact hd _ _ ((hk.size (by positivity) h₁ hu).weaken le_rfl h₂)
    ((hk.size (by positivity) h₁ hw).weaken le_rfl h₂) _ (by positivity)
    fun _ hx i w hw' => (hk.gap (hu.weaken le_rfl h₁) (hw.weaken le_rfl h₁)
      h₀ (cut_gap hr hg hx) i w hw').trans hj

end Einstein
end Vacuum.Repair
