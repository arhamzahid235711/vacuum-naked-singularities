module

public import Vacuum.Geometry.TransportBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Transportable quantities and the cost of a previously controlled
term. This lets the drift use the gain for the boost in a second
pass with exactly the same power of the data and bootstrap sizes.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter

abbrev Form := Lorentz → Tetrad → (Vec → ℝ) → Slopes → Scalar
abbrev Earlier := Lorentz → Tetrad → (Vec → ℝ) → Slopes → Vec → ℝ

def force (F : Form) (p : Scalar) {n : ℕ} {K : Set Vec} (s : SourcePoint n K) :=
  normal (fun y => p y * F s.M s.E s.f s.z y)

def CanTransport (n : ℕ) (K : Set Vec) (F : Form) (p : Scalar) (a : Earlier) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : SourcePoint n K,
    weightedSum n (5/6) (force F p s) s.x ≤ C * (s.charge + a s.M s.E s.f s.z s.x)

def Threshold (n : ℕ) (K : Set Vec) (η : ℝ) : Prop :=
  ∀ {x : Vec} {f : Vec → ℝ} {z : Slopes},
    x ∈ K → ContDiffAt ℝ (↑(n+1:ℕ)) f x → tiltSize (low n) f z x ≤ η →
      absorption n (relative f) x

variable {p q : Scalar} {F : Form} {a : Earlier} {K S : Set Vec} {n : ℕ}
  {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {η e B H : ℝ}

theorem CanTransport.first (h : SourcePoint.Charge (fun s : SourcePoint n K => force F p s)) :
    CanTransport n K F p (fun _ _ _ _ _ => 0) := by
  obtain ⟨C,hC,he⟩ := SourcePoint.weighted h
  exact ⟨C,hC,fun s => by simpa using he s⟩

theorem CanTransport.rate (h : CanTransport n K F p a) (hp : Multiplier p q)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hη : Threshold n K η) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M E f z S e B}, S ⊆ K → StepBudget n M E f z S e B → B^2 ≤ η →
      RayDomain n S (F M E f z) → Anchored S (sumSq n (F M E f z)) (e^2) →
      IntegrableOn (a M E f z) S → (∫ x in S, a M E f z x) ≤ H*(e^2+B^4) →
      Attains S (sumSq n (F M E f z)) (C*(e^2+B^4)) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨D,hD,hd⟩ := hp.transport n hc hk
  have ht := kernelMass_nonneg
  let L := 2+4*kernelMass+H
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨D*(1+A*L),by positivity,?_⟩
  intro M E f z S e B hs hb hw hr hi hu hv
  obtain ⟨G,hg,hh⟩ := hb.geom
  obtain ⟨hj,hk'⟩ := hb.envelope hg
  have he : (∫ x in S, weightedSum n (5/6) (normal (fun y => p y * F M E f z y)) x) ≤
      A*(L*(e^2+B^4)) := by
    apply le_trans (integral_mono_ae ((hr.multiply hp.forward).source_integrable (by norm_num))
      ((hj.fun_add hu).const_mul A) ?_)
    · rw [integral_const_mul,integral_add hj hu]
      apply mul_le_mul_of_nonneg_left ((add_le_add hk' hv).trans _) hA
      unfold L
      linarith only [sq_nonneg e,mul_nonneg ht (sq_nonneg e)]
    filter_upwards [hb.regular,hh,hb.low_tilt] with x hx hg' hl
    have hf := hb.tilted x hx.1
    let s : SourcePoint n K := ⟨⟨x,hs hx.1,f,z,hf.shift,hf.slope_reg,hf.positive,
      hl.trans hb.small,hη (hs hx.1) hf.shift (hl.trans hw)⟩,M,E,hx.2.1,
      hx.2.2.trans hb.small,hf.steady⟩
    exact (ha s).trans (mul_le_mul_of_nonneg_left
      (add_le_add (transport_majorized hx.2.1 hx.2.2 hg' hl) le_rfl) hA)
  apply (hd hs hr hi (sq_nonneg e) (by positivity) he).mono
  rw [mul_assoc D,add_mul 1,one_mul,mul_assoc A]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl) hD

theorem CanTransport.start
    (h : SourcePoint.Charge (fun s : SourcePoint n K => force F p s)) (hp : Multiplier p q)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hη : Threshold n K η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M E f z S e B}, S ⊆ K → StepBudget n M E f z S e B → B^2 ≤ η →
      RayDomain n S (F M E f z) → Anchored S (sumSq n (F M E f z)) (e^2) →
      Attains S (sumSq n (F M E f z)) (C*(e^2+B^4)) := by
  obtain ⟨C,hC,he⟩ := (first h).rate hp hc hk hη (le_refl 0)
  exact ⟨C,hC,fun hs hb hw hr hi => he hs hb hw hr hi (integrable_zero ..) (by simp)⟩

end Vacuum.Geometry.Spin.Spherical.Round
