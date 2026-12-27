module

public import Vacuum.Geometry.FrontSobolev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates in the front Sobolev algebra. The constants
are quantified before any member of the family is chosen. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology ComplexConjugate

structure Priced {Q : Type*} (n : ℕ) (F : Q → Scalar) (a : Q → ℝ) : Prop where
  reg : ∀ q, FrontSmooth n (F q)
  nonneg : ∀ q, 0 ≤ a q
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, amount n (F q) ≤ C * a q

namespace Priced

variable {Q : Type*} {n k : ℕ} {F G : Q → Scalar} {a b : Q → ℝ}
    {c : Scalar}

theorem by_mass (hf : ∀ q, FrontSmooth n (F q)) (ha : ∀ q, amount n (F q) ≤ a q) :
    Priced n F a :=
  ⟨hf,fun q => (amount_nonneg ..).trans (ha q),1,zero_le_one,fun q => by simpa using ha q⟩

theorem mono (hf : Priced n F a) (he : ∀ q, a q ≤ b q) : Priced n F b := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  exact ⟨hf.reg,fun q => (hf.nonneg _).trans (he q),C,hC,
    fun q => (hc q).trans (mul_le_mul_of_nonneg_left (he q) hC)⟩

theorem congr (hf : Priced n F a) (hg : ∀ q, FrontSmooth n (G q))
    (he : ∀ q, ∀ v ∈ doubled, ∀ z ∈ disk,
      ∀ᶠ y in 𝓝 (place 0 v z), y 0 = 0 → F q y = G q y) :
    Priced n G a := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  exact ⟨hg,hf.nonneg,C,hC,fun q => (amount_congr (hf.reg q) (hg q) (he q)).symm.trans_le (hc q)⟩

theorem eq (hf : Priced n F a) (he : ∀ q x, F q x = G q x) : Priced n G a :=
  funext (fun q => funext (he q)) ▸ hf

theorem lower (hf : Priced n F a) (hk : k ≤ n) : Priced k F a := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  have hh (q : Q) := (hf.reg q).lower hk
  exact ⟨hh,hf.nonneg,C,hC,fun q => ((hh q).finite.compare (hf.reg q).finite
    (fun _ _ _ _ => sumSq_mono hk _ _)).trans (hc q)⟩

theorem add (hf : Priced n F a) (hg : Priced n G a) :
    Priced n (fun q x => F q x + G q x) a := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  obtain ⟨D,hD,hd⟩ := hg.bound
  refine ⟨fun q _ ht _ hy => (hf.reg q _ ht _ hy).add (hg.reg q _ ht _ hy),
    hf.nonneg,2*C+2*D,by positivity,fun q => ?_⟩
  rw [add_mul,mul_assoc,mul_assoc 2 D]
  exact (amount_add (hf.reg q) (hg.reg q)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hc q) (by norm_num))
      (mul_le_mul_of_nonneg_left (hd q) (by norm_num)))

theorem scale (hf : Priced n F a) (u : ℂ) :
    Priced n (fun q x => u * F q x) a := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  refine ⟨fun q _ ht _ hy => contDiffAt_const.mul (hf.reg q _ ht _ hy),hf.nonneg,
    normSq u*C,mul_nonneg (normSq_nonneg _) hC,fun q => ?_⟩
  rw [amount_scale _ (hf.reg q),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc q) (normSq_nonneg _)

theorem neg (hf : Priced n F a) : Priced n (fun q x => -F q x) a :=
  (hf.scale (-1)).eq fun _ _ => neg_one_mul _

theorem sub (hf : Priced n F a) (hg : Priced n G a) :
    Priced n (fun q x => F q x - G q x) a :=
  (hf.add hg.neg).eq fun _ _ => (sub_eq_add_neg ..).symm

theorem cnj (hf : Priced n F a) : Priced n (fun q x => conj (F q x)) a := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  exact ⟨fun q _ ht _ hy => regular_cnj (hf.reg q _ ht _ hy),hf.nonneg,C,hC,
    fun q => (amount_conj (hf.reg q)).trans_le (hc q)⟩

theorem mul (hf : Priced n F a) (hg : Priced n G b) (hn : 6 ≤ n) :
    Priced n (fun q x => F q x * G q x) (fun q => a q * b q) := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  obtain ⟨D,hD,hd⟩ := hg.bound
  have hp := productConstant_nonneg n
  have hs := slabCost_nonneg (low n)
  refine ⟨fun q _ ht _ hy => (hf.reg q _ ht _ hy).mul (hg.reg q _ ht _ hy),
    fun q => mul_nonneg (hf.nonneg _) (hg.nonneg _),
    productConstant n * (2*slabCost (low n)) * (C*D),by positivity,fun q => ?_⟩
  rw [mul_assoc _ (C*D),mul_mul_mul_comm C D]
  exact (amount_product hn (hf.reg q) (hg.reg q)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hc q) (hd q) (amount_nonneg ..)
      (mul_nonneg hC (hf.nonneg _))) (by positivity))

theorem fixed (n : ℕ) (hc : Calc.coeff c) :
    Priced n (fun _ : Q => c) (fun _ => 1) := by
  refine ⟨fun _ _ ht _ hy => (hc _ (inside (valid ht _ hy))).of_le (by simp),
    fun _ => zero_le_one,amount n c,amount_nonneg ..,fun _ => ?_⟩
  exact (mul_one _).symm.le

theorem smooth (hf : Priced n F a) (hc : Calc.coeff c) (hn : 6 ≤ n) :
    Priced n (fun q x => c x * F q x) a :=
  ((fixed n hc).mul hf hn).mono (fun _ => (one_mul _).le)

end Priced

end Vacuum.Geometry.Spin.Spherical.Round.Front
