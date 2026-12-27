module

public import Vacuum.Repair.InteriorPatch

/-!
# Local quasilinear equations and finite propagation speeds in state balls
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r T R c : ℝ} {p : Space} {z : Event}
    {L : Law ι r} {U V : Column ι}

def liftColumn (V : ℝ → Field ι) : Column ι := fun i z => V z.1 i z.2

def Law.symbol (L : Law ι r) (u : State ι) : Principal ι := fun k i j => L.A k i j u

def Law.freeze (L : Law ι r) (U : Column ι) : Coefficients ι :=
  fun k i j z => L.A k i j (evaluate U z)

def Law.transmission (L : Law ι r) (c : ℝ) : Prop :=
  ∀ u : State ι, ‖u‖ ≤ r → Signal c (L.symbol u)

theorem Law.finite_speed (L : Law ι r) : ∃ c > (0:ℝ), L.transmission c := by
  let S := closedBall (0 : State ι) r
  have hb (k i j) : Bounded S (L.A k i j) :=
    bounded_compact (isCompact_closedBall ..) fun u hu =>
      ((L.regularA k i j).smooth u (by simpa [S] using hu)).continuousAt.continuousWithinAt
  obtain ⟨B,hB,h⟩ := Dominated.uniform (fun q : Index × ι × ι => L.A q.1 q.2.1 q.2.2)
    (e := 1) (fun _ _ => zero_le_one) (fun _ => hb _ _ _)
  refine ⟨1+matrixCost ι B,add_pos_of_pos_of_nonneg one_pos (matrixCost_nonneg ι hB),
    fun u hu y v => ?_⟩
  have ha : ∀ k i j, |L.symbol u k i j| ≤ B := by
    intro k i j
    simpa [symbol] using h (k,i,j) u (by simpa [S] using hu)
  exact (signal_of_bound hB ha y v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    (total_nonneg _))

structure Solves (L : Law ι r) (T : ℝ) (p : Space) (R : ℝ) (U : Column ι) : Prop where
  regular : ∀ i, Regular T p R (U i)
  ball : ∀ z ∈ cyl T p R, ‖evaluate U z‖ ≤ r
  law : ∀ z ∈ cyl T p R, ∀ i, td (U i) z =
    act (L.freeze U) U i z + L.B i (evaluate U z)

lemma ClassicalSolution.solves {m : ℕ} {C : ℝ} {F : Field ι} {V : ℝ → Field ι}
    (h : ClassicalSolution L m R T C F V) : Solves L T 0 (R/2) (liftColumn V) := by
  refine ⟨fun i z hz => h.regular i z hz.1,fun z hz => h.range z.1 hz.1.le z.2, ?_⟩
  intro z hz i
  exact (h.equation z.1 hz.1 i z.2 (by simpa using hz.2.le)).deriv

lemma smooth_evaluate (h : ∀ i, SmoothAt (U i) z) : ContDiffAt ℝ ∞ (evaluate U) z :=
  contDiffAt_pi.mpr h

lemma smooth_composition (h : ∀ i, SmoothAt (U i) z)
    (hu : ‖evaluate U z‖ ≤ r) {f : State ι → ℝ} (hf : Coeff r f) :
    SmoothAt (f ∘ evaluate U) z := (hf.smooth _ hu).comp _ (smooth_evaluate h)

lemma Solves.principal (h : Solves L T p R U) (k : Index) (i j : ι) :
    Regular T p R (L.freeze U k i j) :=
  fun _ hz => smooth_composition (fun i => h.regular i _ hz) (h.ball _ hz) (L.regularA ..)

lemma coeff_difference {S : Set Event} (h : ∀ z ∈ S, ‖evaluate U z‖ ≤ r)
    (k : ∀ z ∈ S, ‖evaluate V z‖ ≤ r) {f : State ι → ℝ} (hf : Coeff r f) :
    Dominated S (magnitude (U-V)) (fun z => f (evaluate U z) - f (evaluate V z)) := by
  obtain ⟨C,hC,hf⟩ := hf.lip
  exact ⟨C,hC,fun z hz => hf _ _ (h _ hz) (k _ hz)⟩

lemma td_sub {F G : Spacetime} (h : SmoothAt F z) (k : SmoothAt G z) :
    td (F-G) z = td F z - td G z := ((has_td h).sub (has_td k)).deriv

lemma sd_sub {F G : Spacetime} (h : SmoothAt F z) (k : SmoothAt G z) (i : Index) :
    sd i (F-G) z = sd i F z - sd i G z := by
  have hh := ((smooth_space h).differentiableAt (by simp)).hasFDerivAt
  have hk := ((smooth_space k).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (atTime F z.1 - atTime G z.1) z.2 (axis i) = _
  rw [(hh.sub hk).fderiv]
  rfl


end Wave
end Vacuum.Repair
