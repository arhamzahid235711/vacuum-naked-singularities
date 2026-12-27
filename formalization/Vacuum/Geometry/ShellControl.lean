module

public import Vacuum.Geometry.ShellInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Quantitative estimates on the class of all classical optical vacuum
data at an annular point with low coefficient square sum at most one.
All implicit constants are quantified before the spacetime, frame and
point. The order and the fixed compact chart are the only parameters.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Complex Shell
open scoped Topology ComplexConjugate

structure Site (n : ℕ) where
  M : Lorentz
  E : Tetrad
  x : Vec
  fields : ClassicalAt M E n x
  small : geometrySum (low n) M E x ≤ 1

abbrev Signal (n : ℕ) := Site n → Scalar
abbrev Amount (n : ℕ) := Site n → ℝ

variable {n k : ℕ}

structure Control (k : ℕ) (f : Signal n) (a : Amount n) : Prop where
  regular : ∀ s, ContDiffAt ℝ k (f s) s.x
  nonneg : ∀ s, 0 ≤ a s
  estimate : ∀ {K : Set Vec}, IsCompact K → K ⊆ patch →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, s.x ∈ K → sumSq k (f s) s.x ≤ C * a s

namespace Control

variable {a b : Amount n} {f g : Signal n}

theorem mono (h : Control k f a) (he : ∀ s, a s ≤ b s) : Control k f b := by
  refine ⟨h.regular,fun s => (h.nonneg s).trans (he s),?_⟩
  intro K hc hk
  obtain ⟨C,hC,hc'⟩ := h.estimate hc hk
  exact ⟨C,hC,fun s hs => (hc' s hs).trans (mul_le_mul_of_nonneg_left (he s) hC)⟩

theorem congr (h : Control k f a) (he : ∀ s, f s =ᶠ[𝓝 s.x] g s) : Control k g a := by
  refine ⟨fun s => (h.regular s).congr_of_eventuallyEq (he s).symm,h.nonneg,?_⟩
  intro K hc hk
  obtain ⟨C,hC,hc'⟩ := h.estimate hc hk
  exact ⟨C,hC,fun s hs => (sumSq_congr (he s).symm _).trans_le (hc' s hs)⟩

theorem eq (h : Control k f a) (he : ∀ s x, f s x = g s x) : Control k g a :=
  h.congr fun s => Eventually.of_forall (he s)

theorem add (h : Control k f a) (h' : Control k g a) :
    Control k (fun s x => f s x + g s x) a := by
  refine ⟨fun s => (h.regular s).add (h'.regular s),h.nonneg,?_⟩
  intro K hc hk
  obtain ⟨C,hC,hc'⟩ := h.estimate hc hk
  obtain ⟨D,hD,hd⟩ := h'.estimate hc hk
  refine ⟨2*C+2*D,by positivity,fun s hs => ?_⟩
  apply (sumSq_add (h.regular s) (h'.regular s)).trans
  linarith only [hc' s hs,hd s hs]

theorem factor (c : ℂ) (h : Control k f a) : Control k (fun s x => c * f s x) a := by
  refine ⟨fun s => contDiffAt_const.mul (h.regular s),h.nonneg,?_⟩
  intro K hc hk
  obtain ⟨C,hC,hc'⟩ := h.estimate hc hk
  refine ⟨normSq c*C,mul_nonneg (normSq_nonneg _) hC,fun s hs => ?_⟩
  rw [sumSq_const c (h.regular s),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc' s hs) (normSq_nonneg _)

theorem neg (h : Control k f a) : Control k (fun s x => -f s x) a :=
  (h.factor (-1)).eq fun _ _ => neg_one_mul _

theorem sub (h : Control k f a) (h' : Control k g a) :
    Control k (fun s x => f s x - g s x) a :=
  (h.add h'.neg).eq fun _ _ => (sub_eq_add_neg ..).symm

theorem cnj (h : Control k f a) : Control k (fun s x => conj (f s x)) a := by
  refine ⟨fun s => conjCLE.contDiff.contDiffAt.comp _ (h.regular s),h.nonneg,?_⟩
  intro K hc hk
  obtain ⟨C,hC,hc'⟩ := h.estimate hc hk
  exact ⟨C,hC,fun s hs => (sumSq_cnj (h.regular s)).trans_le (hc' s hs)⟩

theorem multiply (h : Control k f a) (h' : Control k g b) :
    Control k (fun s x => f s x * g s x) (fun s => a s * b s) := by
  refine ⟨fun s => (h.regular s).mul (h'.regular s),
    fun s => mul_nonneg (h.nonneg s) (h'.nonneg s),?_⟩
  intro K hc hk
  obtain ⟨C,hC,hc'⟩ := h.estimate hc hk
  obtain ⟨D,hD,hd⟩ := h'.estimate hc hk
  refine ⟨productConstant k*(C*D),mul_nonneg (productConstant_nonneg _) (mul_nonneg hC hD),?_⟩
  intro s hs
  apply (sumSq_rough (h.regular s) (h'.regular s)).trans
  rw [mul_assoc,mul_mul_mul_comm C D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hc' s hs) (hd s hs)
    (sumSq_nonneg ..) (mul_nonneg hC (h.nonneg s))) (productConstant_nonneg _)

theorem smooth (h : Control k f a) {p : Scalar} (hp : coeff p) :
    Control k (fun s x => p x * f s x) a := by
  have hd : Control k (fun _ : Site n => p) (fun _ => 1) := by
    refine ⟨fun s => (hp _ s.fields.inside).of_le (by simp),fun _ => zero_le_one,?_⟩
    intro K hc hk
    obtain ⟨C,hC,hc'⟩ := hp.bounded k hc hk
    exact ⟨C,hC,fun s hs => by rw [mul_one]; exact hc' _ hs⟩
  exact (hd.multiply h).mono (fun _ => (one_mul _).le)

end Control
end Vacuum.Geometry.Spin.Spherical.Calc
