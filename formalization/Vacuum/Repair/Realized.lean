module

public import Vacuum.Repair.ZoomLaunch

/-!
# Uniform smooth launches realized by the same reduced evolution on every ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

structure Realized (m : ℕ) (T R e : ℝ) (A : Data) (M : Lorentz) : Prop
    extends VacuumLaunch m T 0 R e A M where
  realization : ∃ U, Reduced T 0 R U ∧ Initialized 0 R A U ∧ M = chart T 0 R U

structure LaunchMap (m : ℕ) (T R τ b δ C : ℝ) (V : Data → Lorentz) : Prop
    extends VacuumMap m T R τ b δ C V where
  realizes : ∀ e ≥ 0, e ≤ δ → ∀ A, Ready m R e A → Realized (m+3) T R (C*e) A (V A)

variable {m n : ℕ} {T R τ b δ C e d : ℝ} {A D : Data} {M : Lorentz}

lemma Realized.weaken (h : Realized m T R e A M) (hn : n ≤ m) (he : e ≤ d) :
    Realized n T R d A M :=
  ⟨⟨h.domain,h.smooth,h.timelike,h.harmonic,h.vacuum,h.initial,
    fun x hx i j v hv => (h.estimates x hx i j v (hv.trans hn)).trans he⟩,h.realization⟩

lemma Realized.retained (h : Realized m T R e A M) (hr : b+2*τ < R) (ht : τ < T)
    {z : Event} (hz : |z.1| ≤ τ) (hx : ‖z.2‖ ≤ b) : pack z ∈ M.domain := by
  rw [h.domain,pack_diamond,sub_zero]
  exact ⟨hz.trans_lt ht,by linarith⟩

theorem uniform_launch (hm : 2 ≤ m) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b+2*τ < R) (hT : τ < T) :
    ∃ δ C V, LaunchMap m T R τ b δ C V := by
  obtain ⟨r,B,hr⟩ := reduced_band
  obtain ⟨δ,C,Y,h⟩ := evolution B hm hb hτ hR hT
  have hv := h.vacuum hr hb hτ hR hT
  refine ⟨δ,C,_,hv,?_⟩
  intro e he he' A ha
  have hs := (h.launch e he he' A ha.size).1
  exact ⟨hv.launch e he he' A ha.size ha.constraints,Y A,reduced_from_band hr hs,
    initialized hs (cut_eq (by linarith) A),rfl⟩

structure Cluster (n : ℕ) (B a L e : ℝ) (A : Data)
    (F : Lorentz) (G : ℝ → Space → Lorentz) : Prop where
  core : Realized (n+3) (40*B) (300*B) e (zoom a 0 A) F
  shell : ∀ r, a ≤ r → r < L/2 → ∀ p : Space, ‖p‖ = 1 →
    Realized (n+3) 1 (3/16) e (zoom r p A) (G r p)

variable {B a L α : ℝ}

theorem cluster (hn : 2 ≤ n) (hB : 1 ≤ B) :
    ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∃ V W : Data → Lorentz,
    ∀ C, 0 ≤ C → C ≤ δ → ∀ α d a L D A,
    SpatialRepair (n+6) α d a L C D A → 0 < a → a*(1000*B) ≤ L/2 →
      Cluster n B a L (K*C) A (V (zoom a 0 A)) (fun r p => W (zoom r p A)) := by
  obtain ⟨δ,C,V,hv⟩ := uniform_launch (m:=n) (b:=100*B) (τ:=20*B) (T:=40*B)
    (R:=300*B) hn (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨d,K,W,hw⟩ := uniform_launch (m:=n) (b:=1/8) (τ:=1/100) (T:=1)
    (R:=3/16) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨min δ d,lt_min hv.radius hw.radius,max C K,hv.cost.trans_le (le_max_left ..),V,W,?_⟩
  intro e he he' α d' a L D A h ha hL
  refine ⟨(hv.realizes _ he (he'.trans (min_le_left ..)) _ (ready_core h ha hB hL)).weaken
    le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) he),?_⟩
  intro r hr hr' p hp
  exact (hw.realizes _ he (he'.trans (min_le_right ..)) _
    (ready_annular h ha hr hr' hp)).weaken le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) he)

end Einstein
end Vacuum.Repair
