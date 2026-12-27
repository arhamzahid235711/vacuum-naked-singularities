module

public import Vacuum.Geometry.CrossTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Transport of any field for which a fixed smooth integrating factor
removes the linear polar equation. Multiplication and division
are performed on germs before conormal differentiation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Filter
open scoped Topology

variable {S K : Set Vec} {p q f : Scalar} {n : ℕ} {A B c : ℝ}

theorem coeff.multiplies (hp : coeff p) (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : Vec} {f : Scalar}, x ∈ K → ContDiffAt ℝ n f x →
      sumSq n (fun y => p y * f y) x ≤ C * sumSq n f x := by
  obtain ⟨H,hH,he⟩ := hp.bounded n hc hk
  refine ⟨productConstant n * H,mul_nonneg (productConstant_nonneg _) hH,?_⟩
  intro x f hx hf
  apply (sumSq_rough ((hp _ (hk hx)).of_le (by simp)) hf).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (he _ hx) (sumSq_nonneg ..)) (productConstant_nonneg _)

theorem RayDomain.multiply (h : RayDomain n S f) (hp : coeff p) :
    RayDomain n S (fun x => p x * f x) :=
  ⟨h.compact,h.patch_mem,h.annulus,fun x hx =>
    ((hp x (h.patch_mem hx)).of_le (by simp)).mul (h.smooth _ hx)⟩

structure Multiplier (p q : Scalar) : Prop where
  forward : coeff p
  inverse : coeff q
  cancel : ∀ x ∈ patch, q x * p x = 1

theorem Multiplier.inverse_bound (h : Multiplier p q)
    (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : Vec} {f : Scalar}, x ∈ K → ContDiffAt ℝ n f x →
      sumSq n f x ≤ C * sumSq n (fun y => p y * f y) x := by
  obtain ⟨C,hC,he⟩ := h.inverse.multiplies n hc hk
  refine ⟨C,hC,?_⟩
  intro x f hx hf
  have hh : f =ᶠ[𝓝 x] fun y => q y * (p y * f y) :=
    (patch_open.eventually_mem (hk hx)).mono fun y hy => by
      dsimp only
      rw [← mul_assoc,h.cancel y hy,one_mul]
  exact (sumSq_congr hh n).trans_le
    (he hx (((h.forward x (hk hx)).of_le (by simp)).mul hf))

theorem Multiplier.transport (h : Multiplier p q)
    (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S f A B}, S ⊆ K → RayDomain n S f → Anchored S (sumSq n f) A →
      0 ≤ A → 0 ≤ B →
      (∫ x in S, weightedSum n (5/6) (normal (fun y => p y * f y)) x) ≤ B →
      Attains S (sumSq n f) (C*(A+B)) := by
  obtain ⟨H,hH,he⟩ := h.forward.multiplies n hc hk
  obtain ⟨D,hD,hd⟩ := h.inverse_bound n hc hk
  have hr := crossRate_nonneg n
  refine ⟨D*max (2*H) (crossRate n),by positivity,?_⟩
  intro S f A B hs hf ha hA hB hb
  have ht (x : Vec) (hx : x ∈ S) := (hf.smooth x hx).of_le (Nat.cast_le.mpr (Nat.le_succ n))
  have hh := (hf.multiply h.forward).cross (ha.compare hH (fun x hx => he (hs hx) (ht x hx)))
  apply (hh.scale hD).lower (J:=sumSq n f) _ |>.mono
  · rw [mul_assoc D,mul_add (max _ _),← mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      ((mul_le_mul_of_nonneg_left hb hr).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))) hD
  · exact (ae_restrict_mem hf.compact.measurableSet).mono fun x hx => hd (hs hx) (ht _ hx)

end Vacuum.Geometry.Spin.Spherical.Calc
