module

public import Vacuum.Geometry.WeightedNormal
import Mathlib.Tactic.Positivity

/-!
The extra tangential derivative in (G14). One factor may be
differentiated an additional time using a spacetime norm and the
other with a mixed norm. The low sum stays at ⌊(n+1)/2⌋. There is
no angular derivative of a low sum on the right.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Shell Complex
open scoped Topology

variable {n : ℕ} {i : Slot} {x : Vec}

theorem sumSq_inner {f g : Scalar} (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)
    (hg : ContDiffAt ℝ n g x) (i : Slot) :
    sumSq n (fun y => du i f y * g y) x ≤ productConstant n *
      (sumSq (low n) f x * sumSq n g x + sumSq n (du i f) x * sumSq (low n) g x) := by
  apply sumSq_product (du_reg hf i) hg
  intro I J hh
  rcases low_split (a:=(I++[i]).length) (b:=J.length) (n:=n) (by simp; omega) with ha|ha
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
    have ht := sumSq_ge ha f x
    rw [iter_append] at ht
    exact mul_le_mul ht (sumSq_ge (I:=J) (by omega) _ _) (normSq_nonneg _) (sumSq_nonneg ..)
  · apply le_add_of_nonneg_of_le (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
    exact mul_le_mul (sumSq_ge (I:=I) (by omega) _ _) (sumSq_ge ha _ _)
      (normSq_nonneg _) (sumSq_nonneg ..)

variable {a b c d : Amount n} {f g : Signal n}

theorem Control.inner (hf : Control (low n) f a)
    (hd : Control n (fun s => du i (f s)) b) (hg : TwoLevels g c d)
    (hr : ∀ s, ContDiffAt ℝ (↑(n+1 : ℕ)) (f s) s.x) :
    Control n (fun s x => du i (f s) x * g s x) (fun s => a s*c s + b s*d s) := by
  have hl (s : Site n) := mul_nonneg (hf.nonneg s) (hg.high.nonneg s)
  have hq (s : Site n) := mul_nonneg (hd.nonneg s) (hg.small.nonneg s)
  refine ⟨fun s => (du_reg (hr s) i).mul (hg.high.regular s),fun s => add_nonneg (hl s) (hq s),?_⟩
  intro K hc hk
  obtain ⟨A,hA,ha⟩ := hf.estimate hc hk
  obtain ⟨B,hB,hb⟩ := hd.estimate hc hk
  obtain ⟨C,hC,hu⟩ := hg.high.estimate hc hk
  obtain ⟨D,hD,hv⟩ := hg.small.estimate hc hk
  refine ⟨productConstant n * max (A*C) (B*D),
    mul_nonneg (productConstant_nonneg _) (by positivity),?_⟩
  intro s hs
  have hl' := mul_le_mul (ha s hs) (hu s hs) (sumSq_nonneg ..) (mul_nonneg hA (hf.nonneg s))
  have hr' := mul_le_mul (hb s hs) (hv s hs) (sumSq_nonneg ..) (mul_nonneg hB (hd.nonneg s))
  rw [mul_mul_mul_comm A] at hl'
  rw [mul_mul_mul_comm B] at hr'
  apply (sumSq_inner (hr s) (hg.high.regular s) i).trans
  rw [mul_assoc,mul_add (max _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hl'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl s)))
    (hr'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq s))))
    (productConstant_nonneg _)

theorem Control.self (n : ℕ) (f : Signal n) (hr : ∀ s, ContDiffAt ℝ n (f s) s.x) :
    Control n f (fun s => sumSq n (f s) s.x) :=
  ⟨hr,fun _ => sumSq_nonneg ..,fun _ _ => ⟨1,zero_le_one,fun _ _ => (one_mul _).symm.le⟩⟩

theorem Control.leibniz (hf : TwoLevels f a b) (hg : TwoLevels g c d)
    (hr : ∀ s, ContDiffAt ℝ (↑(n+1 : ℕ)) (f s) s.x)
    (ht : ∀ s, ContDiffAt ℝ (↑(n+1 : ℕ)) (g s) s.x) (i : Slot) :
    Control n (fun s => du i (fun y => f s y * g s y))
      (fun s => (b s*c s + sumSq n (du i (f s)) s.x*d s) +
        (d s*a s + sumSq n (du i (g s)) s.x*b s)) := by
  have hu := hf.small.inner (Control.self n _ (fun s => du_reg (hr s) i)) hg hr
  have hv := hg.small.inner (Control.self n _ (fun s => du_reg (ht s) i)) hf ht
  apply ((hu.mono (fun s => le_add_of_nonneg_right (hv.nonneg s))).add
    (hv.mono (fun s => le_add_of_nonneg_left (hu.nonneg s)))).congr
  intro s
  filter_upwards [(hr s).eventually (Inputs.finite _),(ht s).eventually (Inputs.finite _)]
    with y hy hy'
  rw [mul_comm (du i (g s) y)]
  exact (D_product (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp)) _).symm

end Vacuum.Geometry.Spin.Spherical.Calc
