module

public import Vacuum.Geometry.PrimitiveControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The algebraic shell source rules. Products of one geometric and one
curvature field pay the sum of their signed squared exponents. Products
of two geometric fields followed by at most one further low/high
geometric factor use the low coefficient smallness only in the cubic.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Shell Complex
open scoped Topology ComplexConjugate

variable {n : ℕ} {a b c : ℝ} {f g : Signal n}

namespace Demand

theorem add (hf : Demand f a) (hg : Demand g a) : Demand (fun s x => f s x + g s x) a :=
  Control.add hf hg

theorem sub (hf : Demand f a) (hg : Demand g a) : Demand (fun s x => f s x - g s x) a :=
  Control.sub hf hg

theorem factor (hf : Demand f a) (z : ℂ) : Demand (fun s x => z * f s x) a := Control.factor z hf

theorem eq (hf : Demand f a) (he : ∀ s x, f s x = g s x) : Demand g a := Control.eq hf he

theorem congr (hf : Demand f a) (he : ∀ s, f s =ᶠ[𝓝 s.x] g s) : Demand g a := Control.congr hf he

theorem weaken (hf : Demand f a) (hb : b ≤ a) : Demand f b :=
  Control.mono hf fun s => mul_le_mul_of_nonneg_right (mag_anti s.annular hb) s.products_nonneg

end Demand

namespace CoeffBound

theorem cnj (hf : CoeffBound f a) : CoeffBound (fun s x => conj (f s x)) a := TwoLevels.cnj hf

theorem source (hf : CoeffBound f a) (hg : SlotBound g b) (hc : c ≤ a+b) :
    Demand (fun s x => f s x * g s x) c := by
  apply Demand.weaken (a:=a+b) _ hc
  apply (TwoLevels.product hf hg).high.mono
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right s.quadraticCost_nonneg) (mag_nonneg (a+b) s.x))
  rw [mag_add s.annular,Site.productCost]
  exact le_of_eq (by ring)

theorem quadratic (hf : CoeffBound f a) (hg : CoeffBound g b) :
    Quadratic (fun s x => f s x * g s x) (a+b) := by
  have ht := TwoLevels.product hf hg
  constructor
  · apply ht.high.le_factor (by norm_num : (0:ℝ) ≤ 2)
    · intro s
      exact mul_nonneg (mag_nonneg ..) (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))
    · intro s
      rw [mag_add s.annular]
      exact le_of_eq (by ring)
  · apply ht.small.mono
    intro s
    rw [mag_add s.annular]
    exact le_of_eq (by ring)

end CoeffBound

namespace Quadratic

theorem smooth (hf : Quadratic f a) {p : Scalar} (hp : coeff p) :
    Quadratic (fun s x => p x*f s x) a := TwoLevels.smooth hf hp

theorem cubic (hf : Quadratic f a) (hg : CoeffBound g b) :
    Quadratic (fun s x => f s x * g s x) (a+b) := by
  have ht := TwoLevels.product hf hg
  constructor
  · apply ht.high.le_factor (by norm_num : (0:ℝ) ≤ 2)
    · intro s
      exact mul_nonneg (mag_nonneg ..) (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))
    · intro s
      have hz := mul_nonneg (mag_nonneg (a+b) s.x)
        (mul_nonneg (s.geom_nonneg n) (s.geom_nonneg (low n)))
      have hu := mul_le_of_le_one_right hz s.geom_small
      rw [mag_add s.annular] at hu ⊢
      linarith only [hu]
  · apply ht.small.mono
    intro s
    have hz := mul_nonneg (mag_nonneg (a+b) s.x)
      (mul_nonneg (s.geom_nonneg (low n)) (s.geom_nonneg (low n)))
    have hu := mul_le_of_le_one_right hz s.geom_small
    rw [mag_add s.annular] at hu ⊢
    linarith only [hu]

theorem demand (hf : Quadratic f a) (hb : b - 5/6 ≤ a) : Demand f b := by
  apply (show TwoLevels f _ _ from hf).high.mono
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left s.productCost_nonneg) (mag_nonneg b s.x))
  rw [Site.quadraticCost,← mul_assoc (mag b s.x),← mag_add s.annular]
  exact mul_le_mul_of_nonneg_right (mag_anti s.annular hb)
    (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))

end Quadratic
end Vacuum.Geometry.Spin.Spherical.Calc
