module

public import Vacuum.Cap.CutContinuity

/-! Uniform cut estimates on the positive comparison interval 0 < u ≤ v/5.
The physical source bounds need only the individual shell sums and
exact angular chart matching. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round Set MeasureTheory

def onDisk (P : Face) (n : ℕ) (u v ε : ℝ) :=
  ∀ z ∈ disk, P.Sample n (place u v z) ε

structure Cut (P Q : Face) (n : ℕ) (u v ε : ℝ) : Prop where
  width : 0 < u ∧ u ≤ v/5
  scale : v ∈ Icc (1:ℝ) 2
  atlas : coherent P Q u v
  north : onDisk P n u v ε
  south : onDisk Q n u v ε

def squareBox := Icc (α:=Vec) ![0,1,-1,-1] ![2/5,2,1,1]

theorem squareBox_patch : squareBox ⊆ Calc.patch := by
  intro x hx
  have hu : x 0 ≤ 2/5 := hx.2 0
  have hv : 1 ≤ x 1 := hx.1 1
  exact ⟨show 0 < x 1 - x 0 from by linarith,by linarith⟩

variable {P Q : Face} {u v ε : ℝ} {n : ℕ} {a : Slot}

theorem Cut.tile (h : Cut P Q n u v ε) : onTile squareBox u v := by
  have hh : u ≤ 2/5 := by linarith [h.width.2,h.scale.2]
  intro z hz
  constructor
  · intro i
    fin_cases i
    · exact h.width.1.le
    · exact h.scale.1
    · exact hz.1 0
    · exact hz.1 1
  · intro i
    fin_cases i
    · exact hh
    · exact h.scale.2
    · exact hz.2 0
    · exact hz.2 1

def spend (P : Face) (ε : ℝ) (y : Vec) := P.rawControl y ε

theorem onDisk.cost (h : onDisk P n u v ε) :
    IntegrableOn (fun z => P.spend ε (place u v z)) disk := by
  apply ContinuousOn.integrableOn_Icc
  exact fun z hz => ((h z hz).control_cont.comp
    (place_regular u v z 0).continuousAt).continuousWithinAt

theorem onDisk.integral (h : onDisk P n u v ε) (ha : Normal a)
    (hr : sliceReg 1 (P.source a) u v) :
    Round.slice u v (square (P.source a)) ≤ 14000000*Round.slice u v (P.spend ε) := by
  have hs := (hr.weaken (k:=0) (by decide)).sum
  rw [base_sq] at hs
  unfold Round.slice
  rw [← integral_const_mul]
  exact setIntegral_mono_on hs.integrableOn_Icc (h.cost.const_mul _) disk_measurable
    (fun z hz => (h z hz).forcing ha)

theorem Cut.forces (h : Cut P Q n u v ε) (ha : Normal a) :
    both u v (square (P.source a)) (square (Q.source a)) ≤
      14000000*both u v (P.spend ε) (Q.spend ε) := by
  have hr := h.atlas.pair ha
  rw [both,both,mul_add]
  exact add_le_add (h.north.integral ha hr.first.regular) (h.south.integral ha hr.second.regular)

theorem Cut.incoming :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q n u v ε, Cut P Q n u v ε →
      both u v (full P.incoming) (full Q.incoming) ≤ C *
        (both u v (angular P.traceN) (angular Q.traceN) +
          both u v (P.spend ε) (Q.spend ε)) := by
  obtain ⟨C,hC,hb⟩ := incoming_bound isCompact_Icc squareBox_patch
  refine ⟨C*14000000,by positivity,fun P Q n u v ε h => ?_⟩
  refine (hb _ _ _ _ h.tile h.atlas).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have ht : 0 ≤ both u v (angular P.traceN) (angular Q.traceN) :=
    add_nonneg (slice_nonneg (angular_nonneg _)) (slice_nonneg (angular_nonneg _))
  linarith only [h.forces (a:=0) (.inl rfl),ht]

theorem Cut.outgoing :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q n u v ε, Cut P Q n u v ε →
      both u v (angular P.traceL) (angular Q.traceL) ≤ C *
        (both u v (full P.outgoing) (full Q.outgoing) +
          both u v (P.spend ε) (Q.spend ε)) := by
  obtain ⟨C,hC,hb⟩ := outgoing_bound isCompact_Icc squareBox_patch
  refine ⟨C*14000000,by positivity,fun P Q n u v ε h => ?_⟩
  refine (hb _ _ _ _ h.tile h.atlas).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hn (F : Scalar) (x : Vec) : 0 ≤ full F x :=
    add_nonneg (angular_nonneg _ _) (normSq_nonneg _)
  have ht : 0 ≤ both u v (full P.outgoing) (full Q.outgoing) :=
    add_nonneg (slice_nonneg (hn _)) (slice_nonneg (hn _))
  linarith only [h.forces (a:=1) (.inr rfl),ht]

end Vacuum.Cap.Comparison.Face
