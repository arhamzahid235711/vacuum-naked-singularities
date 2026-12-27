module

public import Vacuum.Repair.HarmonicEvolution

/-!
# Spacelike Einstein Cauchy theorem in harmonic coordinates on prescribed diamonds
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def HarmonicAt (M : Lorentz) (x : Vec) :=
  ∀ l : Four, ∑ i, ∑ j, invg M x i j * lc M l i j x = 0

def Constrained (p : Space) (R : ℝ) (A : Data) := ∀ y ∈ ball p R, A.VacuumAt y

structure VacuumLaunch (m : ℕ) (T : ℝ) (p : Space) (R e : ℝ) (A : Data) (M : Lorentz) :
    Prop where
  domain : M.domain = diamond T p R
  smooth : ∀ x ∈ M.domain, ContDiffAt ℝ ∞ M.g x
  timelike : ∀ x ∈ M.domain, invg M x 0 0 < 0
  harmonic : ∀ x ∈ M.domain, HarmonicAt M x
  vacuum : M.IsVacuum
  initial : HarmonicSlice M (ball p R) A
  estimates : ∀ x ∈ M.domain, Jets m e M Lorentz.flat x

def chart (T : ℝ) (p : Space) (R : ℝ) (U : Column Entry) : Lorentz := by
  classical
  exact if h : Reduced T p R U then h.physical else Lorentz.flat

variable {m : ℕ} {T R τ b r δ C e : ℝ} {B : Band harmonic r}
    {Y : Data → Column Entry} {A : Data} {U : Column Entry} {p : Space}

theorem Reduced.chart_eq (h : Reduced T p R U) : chart T p R U = h.physical := by
  unfold chart
  rw [dite_eq_left h]

theorem Reduced.launched (h : Reduced T p R U) (hi : Initialized p R A U) (ht : 0 < T)
    (hv : Constrained p R A) (he : ∀ z ∈ cyl T p R, Mixed m e U z) :
    VacuumLaunch m T p R e A (chart T p R U) := by
  rw [h.chart_eq]
  refine ⟨rfl,fun _ hx => h.smooth (diamond_subset T p R hx),
    fun _ hx => (h.good_at (diamond_subset T p R hx)).timelike,?_,
    h.physical_vacuum hi ht hv,h.harmonic_physical hi ht hv,?_⟩
  · intro x hx l
    have hx' : x ∈ h.M.domain := diamond_subset T p R hx
    have hz := h.gauge_zero (h.gauge_initial (h.harmonic_slice hi ht hv) hv) hx l
    change ∑ i, ∑ j, invg h.M x i j * lc h.M l i j x = 0
    simp only [h.lc_value hx',h.inv_eq]
    exact hz
  intro x hx
  obtain ⟨z,rfl⟩ := pack.surjective x
  have hz := pack_mem.mp (diamond_subset T p R hx)
  exact h.metric_jets hz (he _ hz)

structure VacuumMap (m : ℕ) (T R τ b δ C : ℝ) (V : Data → Lorentz) : Prop where
  radius : 0 < δ
  cost : 0 < C
  launch : ∀ e ≥ 0, e ≤ δ → ∀ A, LocalData (m+7) R e A → Constrained 0 R A →
    VacuumLaunch (m+3) T 0 R (C*e) A (V A)
  continuity : ∀ A B, LocalData (m+7) R δ A → LocalData (m+7) R δ B →
    ∀ d ≥ 0, GapData (m+7) R d A B →
    ∀ z : Event, |z.1| ≤ τ → ‖z.2‖ ≤ b → Jets m (C*d) (V A) (V B) (pack z)

theorem Evolution.vacuum (h : Evolution B m T R τ b δ C Y) (hr : BandGood r)
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hR : b+2*τ < R) (hT : τ < T) :
    VacuumMap m T R τ b δ C (fun A => chart T 0 R (Y A)) := by
  have hp : 0 < R := by linarith
  refine ⟨h.radius,h.cost,?_,?_⟩
  · intro e he he' A ha hv
    obtain ⟨ho,hb⟩ := h.launch _ he he' A ha
    exact (reduced_from_band hr ho).launched (initialized ho (cut_eq hp A))
      (hτ.trans_lt hT) hv hb
  intro A W ha hw d hd hg z ht hx
  have hu := reduced_from_band hr (h.launch _ h.radius.le le_rfl _ ha).1
  have hv := reduced_from_band hr (h.launch _ h.radius.le le_rfl _ hw).1
  rw [hu.chart_eq,hv.chart_eq]
  have hz : z ∈ cyl T 0 R := ⟨ht.trans_lt hT,by rw [sub_zero]; linarith⟩
  exact hu.metric_gap hv hz (h.continuity A W ha hw _ hd hg z ht hx)

theorem vacuum_cauchy (hm : 2 ≤ m) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b+2*τ < R) (hT : τ < T) :
    ∃ δ C V, VacuumMap m T R τ b δ C V := by
  obtain ⟨r,B,hr⟩ := reduced_band
  obtain ⟨δ,C,Y,h⟩ := evolution B hm hb hτ hR hT
  exact ⟨δ,C,_,h.vacuum hr hb hτ hR hT⟩

end Einstein
end Vacuum.Repair
