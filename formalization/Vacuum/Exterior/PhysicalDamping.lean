module

public import Vacuum.Exterior.ConformalDamping

/-!
Signed generator and meridian profile on the prescribed physical cut
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

open Incoming

/-- All estimates use ε = dγ εSR. No bound on an inverse proportional
to ε⁻² is involved in choosing the data on the outgoing sheet. -/
def Signed (S : Seed) (I : InteriorInput) (β ε : ℝ) : Prop :=
  0 < ε ∧ (0 < I.κ ∧ I.κ ≤ ε^2/8) ∧
  (∀ o y, Angular.divV (I.trace.g o) (I.trace.b o) y/2 - 2*I.κ ≤ -(ε^2/5)) ∧
  ∃ V z, Velocity V ∧ I.trace.b north = drift 1 V ∧ I.trace.b south = drift (-1) V ∧
    Defect S ε I.κ (P V) (div V) ∧ |z| ≤ 1/13 ∧ Profile V (β*ε^2/4) z

variable {O : Orders} {J : Options O} {i : Prescription} {C β : ℝ}

theorem Sample.Uniform.signed {d : Sample J i C} (h : d.Uniform)
    (hc : d.I.trace.valid J.K) (hw : J.S.γ^2 ≤ β/8) : Signed J.S d.I β d.ε := by
  obtain ⟨z,hz,hp⟩ := h.profile hw
  obtain ⟨hκ,hκ',_⟩ := h.damping true 0
  refine ⟨d.positive,⟨hκ,hκ'⟩,?_,d.V,z,d.flow,d.as_drift true,d.as_drift false,h.defect,hz,hp⟩
  intro o y
  have h₂ : d.I.trace.valid 2 := by
    have hk : (2 : WithTop ℕ∞) ≤ J.K := by
      have := Sample.reserve J
      exact_mod_cast (by omega : 2 ≤ J.K)
    exact ⟨hc.1,fun p x => ⟨(hc.2 p x).1,(hc.2 p x).2.1.of_le hk,(hc.2 p x).2.2.of_le hk⟩⟩
  obtain ⟨j,hj,_⟩ := Frame.cover (skyChart o y)
  have hd := (Incoming.patch h₂ hj).div_eq (fun x => (hc.2 o x).1) (fun x => (hc.2 (pole j) x).1)
  change (front d.I.trace o).δ y / 2 - _ ≤ _
  rw [hd]
  exact (h.damping j _).2.2

theorem Sample.transfer (h : ∀ᶠ d : Sample J i C in comap Sample.e (𝓝[>] (0:ℝ)), d.Uniform)
    (hw : J.S.γ^2 ≤ β/8) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ I F, J.supplied i I F C e → Signed J.S I β (J.S.d*e) := by
  have he : Tendsto (fun e => C*(J.S.d*e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul
      J.S.d).const_mul C
  filter_upwards [eventually_comap.mp h,he.eventually_lt_const (show (0:ℝ) < 1/72 by norm_num),
    self_mem_nhdsWithin] with e hs hm hp
  intro I F hi
  let d : Sample J i C := ⟨e,hp,I,F,hi⟩
  exact (hs d rfl).signed (Frame.supplied_cut hi hm.le) hw

theorem conformal_profile (J : Options O) (C : ℝ) (hw : J.S.γ^2 ≤ β/8) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ I F, J.supplied .conformal I F C e →
      Signed J.S I β (J.S.d*e) :=
  Sample.transfer (Sample.Conformal.damping J C) hw
end Latitude
end Vacuum.Exterior
