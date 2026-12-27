module

public import Vacuum.Exterior.ScalarLimit
public import Vacuum.Exterior.CovariantDrift

/-!
Covariance of the constraint and its validity across the sky
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

open Vacuum.Exterior.Angular

variable {A B : Front} {x : Label} {φ : One}
private theorem cycle (J g S : Screen) :
    ((g * (J * S * J.transpose))^2).trace =
    ((J.transpose * g * J * S)^2).trace := by
  simp only [pow_two,← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc]

theorem norm_invariant (ha : ∀ y, (A.g y).PosDef) (hb : ∀ y, (B.g y).PosDef)
    (hp : Change.Patch φ A B x) :
    Latitude.strain A.g A.b x = Latitude.strain B.g B.b (φ x) := by
  unfold Latitude.strain
  rw [square_trace (ha x) (symmetric_strain ha A.b x),
    square_trace (hb _) (symmetric_strain hb B.b _)]
  change (((A.g x)⁻¹ * A.S x)^2).trace = (((B.g (φ x))⁻¹ * B.S (φ x))^2).trace
  rw [hp.strain ha hb,Front.congruence_apply,cycle,hp.dual ha hb]

theorem scalar_invariant (ha : ∀ y, (A.g y).PosDef) (hb : ∀ y, (B.g y).PosDef)
    (hp : ∀ᶠ y in 𝓝 x, Change.Patch φ A B y)
    (hd : DifferentiableAt ℝ (θ B.g B.b) (φ x)) {κ : ℝ} (hs : B.scalar κ (φ x)) :
    A.scalar κ x := by
  have h := hp.self_of_nhds
  have he : θ A.g A.b =ᶠ[𝓝 x] θ B.g B.b ∘ φ :=
    hp.mono fun _ h' => congrArg (fun z : ℝ => -2 + z) (h'.div_eq ha hb)
  have ht : act A.b A.δ x = act B.b B.δ (φ x) := by
    change act A.b (divV A.g A.b) x = act B.b (divV B.g B.b) (φ x)
    rw [← θ_act,← θ_act,act,act,D,D,he.fderiv_eq,
      fderiv_comp _ hd (h.smooth.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply,h.b.self_of_nhds]
  change A.δ x - act A.b A.δ x =
    A.δ x ^ 2 / 2 + Latitude.strain A.g A.b x / 4 + κ * (2*A.δ x - 4)
  rw [ht,norm_invariant ha hb h,h.div_eq ha hb]
  exact hs

def front (C : Instability.Cut) (o : Sky) : Front := ⟨C.g o,C.b o,0,0,0⟩

open Latitude.Frame
theorem patch {C : Instability.Cut} (hc : C.valid 2)
    {o p : Sky} (h : skyChart o x ∈ domain p) :
    Change.Patch (transition id o p) (front C o) (front C p) x := by
  exact ⟨smooth h _, (near h).mono fun _ hy => metric_formula hc.1 hy,
    (near h).mono fun _ hy => (hc.1 _ _ _ _ (change hy).symm).2.1,
    (hc.2 o x).2.1.differentiableAt (by norm_num),
    (hc.2 p _).2.1.differentiableAt (by norm_num),
    (hc.2 o x).2.2.differentiableAt (by norm_num),
    (hc.2 p _).2.2.differentiableAt (by norm_num)⟩


theorem scalar {I : InteriorInput} {p ε m : ℝ} (ha : I.classicallyVacuum) (hs : I.split)
    (hi : I.incoming 3 p ε m) (hp : p + 2*I.κ < 1) (hm : m ≤ 1/72) (o : Sky) (y : Label) :
    Front.scalarEquation (I.trace.g o) (I.trace.b o) I.κ y := by
  have hc := valid (n := 2) ha hi hm
  obtain ⟨j,hj,hd⟩ := cover (skyChart o y)
  obtain ⟨M,h⟩ := realize ha (pole j)
  exact scalar_invariant (A := front I.trace o) (B := front I.trace (pole j))
    (φ := transition id o (pole j)) (κ := I.κ)
    (fun z => (hc.2 o z).1) (fun z => (hc.2 (pole j) z).1)
    ((near hj).mono fun _ hz => patch hc hz)
    (expansion_limit ha h hi hp hm hd).here (scalar_disk ha hs hi hp hm hd j)

/-- Uniform in the supplied cut and in the choice of prescription.
This uses just three measured orders and the strict gap in the loss exponent. -/
theorem supplied_scalar {O : Orders} (J : Options O) (C : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i I F, J.supplied i I F C e →
      ∀ o y, Front.scalarEquation (I.trace.g o) (I.trace.b o) I.κ y := by
  have he : Tendsto (fun e => C*(J.S.d*e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul
      J.S.d).const_mul C
  filter_upwards [he.eventually_lt_const (show (0:ℝ) < 1/72 by norm_num),
    he.eventually_lt_const (show 0 < (1-J.p₀)/2 by linarith [J.rates.2])] with e hm hr
  intro i I F h
  obtain ⟨b,hb,hi⟩ := h.1
  obtain ⟨h₁,h₂⟩ := Latitude.Slice.levels J
  exact scalar hi.1 hi.2.1 (hi.2.2.2 3 (by omega)).1
    (by linarith [(le_abs_self _).trans hi.2.2.1]) hm.le

end Incoming
end Vacuum.Exterior
