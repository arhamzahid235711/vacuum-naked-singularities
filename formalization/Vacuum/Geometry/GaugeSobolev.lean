module

public import Vacuum.Geometry.LaunchQuantities
public import Vacuum.Geometry.MixedSobolev
public import Vacuum.Geometry.FrameClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The three-derivative Sobolev step for the actual optical gauge on a
normalized annulus. In particular the low pointwise part of (9)
does not require a separate bound if the indicated mixed estimates
hold through three more orders.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open MeasureTheory Set Filter Calc Shell Complex

variable {M : Lorentz} {E : Tetrad} {x : Vec} {S : Set Vec} {n k : ℕ} {A a b : ℝ}

namespace Launch.Chart

theorem normalized (h : Chart M E S) (hx : x ∈ S) (hr : x ∈ RatioBand.full) :
    NormalizedAt M E x := by
  obtain ⟨hv,hw,hu⟩ := RatioBand.bounds hr
  exact ⟨(h.regular x hx).toFrameTwo,(h.fixed x hx).self_of_nhds,h.dual x hx,
    (h.regular x hx).parallel,hv.1,hw,hu⟩

theorem smooth (h : Chart M E S) (n : ℕ) (hc : IsCompact S) (hr : S ⊆ RatioBand.full) :
    SmoothPiece M E n S :=
  ⟨hc,fun _ hx => h.normalized hx (hr hx),fun _ hx => (h.metric _ hx).of_le (by simp),
    fun _ hx i => (h.frame _ hx i).of_le (by simp)⟩

theorem classical (h : Chart M E S) (n : ℕ) (hx : x ∈ S) (hr : x ∈ RatioBand.full)
    (hn : x 0 ≠ 0) : ClassicalAt M E n x :=
  ⟨h.normalized hx hr,RatioBand.annulus hr hn,h.vacuum,(h.metric _ hx).of_le (by simp),
    fun i => (h.frame _ hx i).of_le (by simp),h.fixed _ hx⟩

end Launch.Chart

namespace Calc

def geometryCost (k : ℕ) : ℝ :=
  ((Fintype.card (Slot × Slot) : ℝ) + (Fintype.card Entry : ℝ)) * Round.slabCost k

theorem geometryCost_nonneg (k : ℕ) : 0 ≤ geometryCost k :=
  mul_nonneg (by positivity) (Round.slabCost_nonneg _)

theorem ClassicalAt.scaled_reg (h : ClassicalAt M E n x) (i : Entry) :
    ContDiffAt ℝ n (scaledField M E i) x :=
  (radial_reg _ h.inside h.off).mul
    ((h.reserve.entry_regular i).of_le (Nat.cast_le.mpr (Nat.le_succ _)))

theorem velocity_ge (M : Lorentz) (E : Tetrad) (n : ℕ) (x : Vec) (i : Slot × Slot) :
    sumSq n (Defect.velocities.field i (velocity E)) x ≤ geometrySum n M E x :=
  le_add_of_le_of_nonneg (Finset.single_le_sum
    (f:=fun j => sumSq n (Defect.velocities.field j (velocity E)) x)
    (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ _)) (Finset.sum_nonneg fun _ _ => sumSq_nonneg ..)

theorem geometry_sobolev
    (hh : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y)
    (h : Attains (RatioBand.strip a b) (geometrySum n M E) A)
    (hab : a < b) (hk : k+3 ≤ n) (hx : x ∈ RatioBand.strip a b) (hn : x 0 ≠ 0) :
    geometrySum k M E x ≤ geometryCost k * A := by
  have hv (i : Slot × Slot) : sumSq k (Defect.velocities.field i (velocity E)) x ≤
      Round.slabCost k * A :=
    Round.mixed_off (h.lower (Eventually.of_forall fun _ => velocity_ge ..)) hab
      (fun _ hy hu => ofRealCLM.contDiff.contDiffAt.comp _
        ((hh _ hy hu).velocity_reg _ _)) hk hx hn
  have hc (i : Entry) : sumSq k (scaledField M E i) x ≤ Round.slabCost k * A :=
    Round.mixed_off (h.lower (Eventually.of_forall fun _ => geometrySum_ge ..)) hab
      (fun _ hy hu => (hh _ hy hu).scaled_reg _) hk hx hn
  apply (add_le_add (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hv i)
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hc i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,geometryCost]
  ring

end Calc
end Vacuum.Geometry.Spin.Spherical
