module

public import Vacuum.Geometry.RoundSystemBound

/-!
The conormal gain on the physically measured null second
fundamental forms. The incoming scalar is half the trace.
The outgoing scalar contains half the trace and the twist.
The physical shear norms are exactly those of Bₘ and C_{m̄}
in RecoveryNorms. The explicit source rawSource contains
the remaining curvature, torsion and frame terms.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter Set
open scoped ComplexConjugate Topology

variable {M N : Lorentz} {E F : Tetrad} {f g : Scalar} {x : Vec} {n : ℕ}
    {u v : ℝ} {K : Set Vec}

theorem angularSum_congr (he : f =ᶠ[𝓝 x] g) (n : ℕ) :
    angularSum n f x = angularSum n g x := by
  have hd (i : Slot) : du i f =ᶠ[𝓝 x] du i g :=
    (eventually_eventually_nhds.mpr he).mono fun _ hh => D_congr hh _
  rw [angularSum,angularSum,sumSq_congr (hd 2),sumSq_congr (hd 3)]

theorem angularSum_cnj (hf : ContDiffAt ℝ (↑(n+1:ℕ)) f x) :
    angularSum n (fun y => conj (f y)) x = angularSum n f x := by
  have hd (i : Slot) : sumSq n (du i (fun y => conj (f y))) x = sumSq n (du i f) x := by
    apply Finset.sum_congr rfl
    intro I hI
    have he := iter_linear conjCLE.toContinuousLinearMap hf
      (I:=I++[i]) (by simpa using (mem_bundle n I).mp hI)
    rw [iter_append,iter_append] at he
    exact (congrArg normSq he).trans (normSq_conj _)
  rw [angularSum,angularSum,hd,hd]

def incomingTrace (M : Lorentz) (E : Tetrad) (x : Vec) : ℂ := ↑(trN M E x)/2

def outgoingPair (M : Lorentz) (E : Tetrad) (x : Vec) := onM M E x Coefficients.C

theorem incoming_scalar (h : OpticalAt M E x) :
    highSum 0 n (shapeScalar M E 0) x = angularSum n (incomingTrace M E) x := by
  have he : shapeScalar M E 0 =ᶠ[𝓝 x] incomingTrace M E :=
    h.optical_near.mono fun _ hy => hy.scalarN_eq
  simp only [highSum,ite_true,add_zero,angularSum_congr he]

theorem outgoing_shear (h : Reserve M E n x) :
    angularSum n (shapeShear M E 1) x = angularSum n (Cbar M E) x ∧
    highSum 2 n (shapeShear M E 1) x =
      angularSum n (Cbar M E) x + sumSq n (Cbar M E) x := by
  have he : Cbar M E = fun y => conj (shapeShear M E 1 y) := by
    funext y
    simp [shearL_eq]
  have hs := (shape_regular h 1).1
  have ht := sumSq_cnj (hs.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
  simp only [he,highSum,angularSum_cnj hs,ht]
  norm_num

theorem outgoing_scalar (h : Reserve M E n x) :
    angularSum n (shapeScalar M E 1) x = angularSum n (outgoingPair M E) x := by
  have he : outgoingPair M E = fun y => conj (shapeScalar M E 1 y) := by
    funext y
    simp [scalarL_eq,outgoingPair]
  rw [he,angularSum_cnj (shape_regular h 1).2]

def forces (n : ℕ) (M N : Lorentz) (E F : Tetrad) (a : Slot) (u v : ℝ) :=
  slice u v (sumSq n (rawSource M E a)) + slice u v (sumSq n (rawSource N F a))

def shearAndAngle (n : ℕ) (f : Scalar) (x : Vec) := angularSum n f x + sumSq n f x

theorem incoming_gain (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N E F u v, onTile K u v → Atlas M N E F n u v →
      slice u v (angularSum n (Bm M E)) ≤ C *
        (slice u v (angularSum n (incomingTrace M E)) +
          slice u v (angularSum n (incomingTrace N F)) + forces n M N E F 0 u v) := by
  obtain ⟨C,hC,hb⟩ := conormal_comparison true n hc hk
  refine ⟨C,hC,fun M N E F u v ht h => ?_⟩
  have h₁ : slice u v (highSum 0 n (shapeScalar M E 0)) =
      slice u v (angularSum n (incomingTrace M E)) :=
    MeasureTheory.setIntegral_congr_fun disk_measurable fun z _ => incoming_scalar (h.optical₁ z)
  have h₂ : slice u v (highSum 0 n (shapeScalar N F 0)) =
      slice u v (angularSum n (incomingTrace N F)) :=
    MeasureTheory.setIntegral_congr_fun disk_measurable fun z _ => incoming_scalar (h.optical₂ z)
  simpa only [target,bill,spin,physical,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false,h₁,h₂,shearN_eq,forces,add_assoc] using
    hb _ _ u v ht (h.pair (a:=0) (.inl rfl))

theorem outgoing_gain (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N E F u v, onTile K u v → Atlas M N E F n u v →
      slice u v (angularSum n (outgoingPair M E)) ≤ C *
        (slice u v (shearAndAngle n (Cbar M E)) +
          slice u v (shearAndAngle n (Cbar N F)) + forces n M N E F 1 u v) := by
  obtain ⟨C,hC,hb⟩ := conormal_comparison false n hc hk
  refine ⟨C,hC,fun M N E F u v ht h => ?_⟩
  have h₀ : slice u v (angularSum n (shapeScalar M E 1)) =
      slice u v (angularSum n (outgoingPair M E)) :=
    MeasureTheory.setIntegral_congr_fun disk_measurable fun z _ =>
      outgoing_scalar ((h.regular₁ z).weaken (Nat.le_succ n))
  have h₁ : slice u v (highSum 2 n (shapeShear M E 1)) =
      slice u v (shearAndAngle n (Cbar M E)) :=
    MeasureTheory.setIntegral_congr_fun disk_measurable fun z _ =>
      (outgoing_shear ((h.regular₁ z).weaken (Nat.le_succ n))).2
  have h₂ : slice u v (highSum 2 n (shapeShear N F 1)) =
      slice u v (shearAndAngle n (Cbar N F)) :=
    MeasureTheory.setIntegral_congr_fun disk_measurable fun z _ =>
      (outgoing_shear ((h.regular₂ z).weaken (Nat.le_succ n))).2
  simpa only [target,bill,spin,physical,Bool.not_false,ite_true,Bool.false_eq_true,
    ite_false,h₀,h₁,h₂,forces,add_assoc] using hb _ _ u v ht (h.pair (a:=1) (.inr rfl))

end Vacuum.Geometry.Spin.Spherical.Round
