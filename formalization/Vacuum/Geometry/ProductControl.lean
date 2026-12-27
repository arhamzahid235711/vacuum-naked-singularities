module

public import Vacuum.Geometry.ShellControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
High/low product control and signed powers. A component with exponent
a has conormal square sum bounded by a constant times |u/v|^a times
the corresponding energy. These powers are not norms of separately
differentiated coordinate coefficients.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Shell Complex
open scoped ComplexConjugate

variable {n : ℕ} {a b c d : Amount n} {f g : Signal n}

theorem Control.product (hf : Control n f a) (hg : Control n g b)
    (hf' : Control (low n) f c) (hg' : Control (low n) g d) :
    Control n (fun s x => f s x * g s x) (fun s => c s*b s + a s*d s) := by
  have hl (s : Site n) := mul_nonneg (hf'.nonneg s) (hg.nonneg s)
  have hr (s : Site n) := mul_nonneg (hf.nonneg s) (hg'.nonneg s)
  refine ⟨fun s => (hf.regular s).mul (hg.regular s),fun s => add_nonneg (hl s) (hr s),?_⟩
  intro K hc hk
  obtain ⟨A,hA,ha⟩ := hf.estimate hc hk
  obtain ⟨B,hB,hb⟩ := hg.estimate hc hk
  obtain ⟨C,hC,hu⟩ := hf'.estimate hc hk
  obtain ⟨D,hD,hv⟩ := hg'.estimate hc hk
  let T := max (C*B) (A*D)
  refine ⟨productConstant n * T,mul_nonneg (productConstant_nonneg _) (by unfold T; positivity),?_⟩
  intro s hs
  have hl' := mul_le_mul (hu s hs) (hb s hs) (sumSq_nonneg ..) (mul_nonneg hC (hf'.nonneg s))
  have hr' := mul_le_mul (ha s hs) (hv s hs) (sumSq_nonneg ..) (mul_nonneg hA (hf.nonneg s))
  rw [mul_mul_mul_comm C] at hl'
  rw [mul_mul_mul_comm A] at hr'
  apply (sumSq_tame (hf.regular s) (hg.regular s)).trans
  rw [mul_assoc,mul_add T]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hl'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl s)))
    (hr'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hr s))))
    (productConstant_nonneg _)

structure TwoLevels (f : Signal n) (a c : Amount n) : Prop where
  high : Control n f a
  small : Control (low n) f c

namespace TwoLevels

theorem cnj (hf : TwoLevels f a c) : TwoLevels (fun s x => conj (f s x)) a c :=
  ⟨hf.high.cnj,hf.small.cnj⟩

theorem smooth (hf : TwoLevels f a c) {p : Scalar} (hp : coeff p) :
    TwoLevels (fun s x => p x * f s x) a c :=
  ⟨hf.high.smooth hp,hf.small.smooth hp⟩

theorem product (hf : TwoLevels f a c) (hg : TwoLevels g b d) :
    TwoLevels (fun s x => f s x * g s x) (fun s => c s*b s + a s*d s) (fun s => c s*d s) :=
  ⟨hf.high.product hg.high hf.small hg.small,hf.small.multiply hg.small⟩

theorem mono (hf : TwoLevels f a c) (h : ∀ s, a s ≤ b s) (h' : ∀ s, c s ≤ d s) :
    TwoLevels f b d := ⟨hf.high.mono h,hf.small.mono h'⟩

end TwoLevels

namespace Site

variable (s : Site n)

def geom (k : ℕ) := geometrySum k s.M s.E s.x

def curv (k : ℕ) := curvatureSum k (W s.M s.E) s.x

def connection (i : Entry) := connectionField s.M s.E i

def curvature (i : Fin 5) (y : Vec) := W s.M s.E y i

def productCost := s.geom (low n) * s.curv n + s.geom n * s.curv (low n)

def quadraticCost := mag (-(5/6)) s.x * (s.geom n * s.geom (low n))

def products := s.productCost + s.quadraticCost

theorem annular : Annular s.x := s.fields.annulus

theorem geom_nonneg (k : ℕ) : 0 ≤ s.geom k := geometrySum_nonneg ..

theorem curv_nonneg (k : ℕ) : 0 ≤ s.curv k := curvatureSum_nonneg _ _ s.annular

theorem geom_small : s.geom (low n) ≤ 1 := s.small

theorem productCost_nonneg : 0 ≤ s.productCost :=
  add_nonneg (mul_nonneg (s.geom_nonneg _) (s.curv_nonneg _))
    (mul_nonneg (s.geom_nonneg _) (s.curv_nonneg _))

theorem quadraticCost_nonneg : 0 ≤ s.quadraticCost :=
  mul_nonneg (mag_nonneg ..) (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))

theorem products_nonneg : 0 ≤ s.products :=
  add_nonneg s.productCost_nonneg s.quadraticCost_nonneg

end Site
end Vacuum.Geometry.Spin.Spherical.Calc
