module

public import Vacuum.Repair.CauchyState

/-!
# Smooth two-sided quasilinear wave dynamics with uniform lifespan and dependence
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R b τ : ℝ} {m : ℕ}

def CauchyMap (H : Band Q r) (m : ℕ) (R T b τ δ C : ℝ)
    (V : Wave.Field (Pairs ι) → Column ι) : Prop :=
  (∀ e ≥ 0, e ≤ δ → ∀ U, SmallSlice (m+6) (2*R) e U →
    Evolved H T R U (V U) ∧
    ∀ z ∈ cyl T 0 R, Mixed (m+3) (C*e) (V U) z) ∧
  (∀ U W, SmallSlice (m+6) (2*R) δ U → SmallSlice (m+6) (2*R) δ W →
    ∀ d ≥ 0, (∀ x, ‖x‖ < R → JetDifference (m+6) d U W x) →
    ∀ z : Event, |z.1| ≤ τ → ‖z.2‖ ≤ b → MixedGap m (C*d) (V U) (V W) z)

theorem Band.cauchy (H : Band Q r) (hm : 2 ≤ m) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b+2*τ < R) (hT : τ < T) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ V, CauchyMap H m R T b τ δ C V := by
  obtain ⟨s,K,hs⟩ := H.background.control (m+5)
  obtain ⟨a,ha,C,hC,Y,hy,hd⟩ := robust_launch H.law m hm zero_le_two H.transmission hb hτ
    (R:=2*R) (by linarith) hT
  rw [mul_div_cancel_left₀ R (by norm_num : (2:ℝ) ≠ 0)] at hy hd
  let δ := min s (a/K)
  have hK := hs.constant
  have hδ : 0 < δ := lt_min hs.radius (div_pos ha hK)
  have h₁ : δ ≤ s := min_le_left ..
  have h₂ {e} (he : e ≤ δ) : K*e ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (he.trans (min_le_right ..))
  refine ⟨δ,hδ,C*K,mul_pos hC hK,fun U => field (liftColumn (Y (prepare Q U))),?_,?_⟩
  · intro e he he' U hu
    obtain ⟨hi,hh,hm⟩ := hy _ (mul_nonneg hK.le he) (h₂ he') _
      (hs.size he (he'.trans h₁) hu)
    have ht := hτ.trans_lt hT
    refine ⟨evolve ht hh (fun i => congrFun hi i),?_⟩
    rw [mul_assoc]
    exact fun z hz i w hw => hm z hz (i,fieldSlot) w hw
  intro U W hu hw d h₀ hgap z ht hx i w hl
  have hi (x) (hx : ‖x‖ < R) := hs.gap (hu.weaken le_rfl h₁)
    (hw.weaken le_rfl h₁) h₀ (hgap x hx)
  have hv := hd _ _ ((hs.size hδ.le h₁ hu).weaken le_rfl (h₂ le_rfl))
    ((hs.size hδ.le h₁ hw).weaken le_rfl (h₂ le_rfl)) (K*d) (mul_nonneg hK.le h₀)
    (fun x hx i w hw => hi x hx i w (by omega))
  rw [mul_assoc]
  exact hv z ht hx (i,fieldSlot) w hl

theorem wave_cauchy (h : Background Q) (hm : 2 ≤ m) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b+2*τ < R) (hT : τ < T) :
    ∃ r, ∃ H : Band Q r, ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ V, CauchyMap H m R T b τ δ C V := by
  obtain ⟨r,H⟩ := h.band
  exact ⟨r,H,H.cauchy hm hb hτ hR hT⟩

end Hyper
end Vacuum.Repair
