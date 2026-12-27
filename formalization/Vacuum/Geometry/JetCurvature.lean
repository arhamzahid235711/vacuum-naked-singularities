module

public import Vacuum.Geometry.JetCartan
public import Vacuum.Geometry.PolarExample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Full ordinary jet comparisons for the second Cartan identity and
the null Weyl components. The cost is two ordinary coordinate orders. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex
open scoped Topology ContDiff

variable {P : Type*} {s : Table P} {m n : ℕ}
  {f g u v : P → Vec → ℝ}

theorem RClose.neg (h : RClose s m f g) :
    RClose s m (fun p x => -f p x) (fun p x => -g p x) := by
  simpa using RClose.mul (RClose.const s m (-1)) h

theorem RClose.div (h : RClose s m f g) (c : ℝ) :
    RClose s m (fun p x => f p x/c) (fun p x => g p x/c) := by
  simpa only [div_eq_mul_inv] using RClose.mul h (RClose.const s m c⁻¹)

theorem RClose.complex (h : RClose s m f g) (k : RClose s m u v) :
    Close s m (fun p x => ⟨f p x,u p x⟩) (fun p x => ⟨g p x,v p x⟩) := by
  have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = ↑a + ↑b * I := by apply Complex.ext <;> simp
  simp only [he]
  exact Close.add h (Close.mul k (Close.const s m I))

namespace Trial

theorem raised_cmp (hm : m+1 ≤ n) (i j k : Slot) :
    RClose (base n) m (fun p x => raised p.M p.E x i j k)
      (fun _ x => raised spacetime field x i j k) := by
  rcases show k=0 ∨ k=1 ∨ Horizontal k by unfold Horizontal; fin_cases k <;> decide with rfl|rfl|hk
  · apply RClose.congr ((rotation hm i j 1).neg.div 2)
    · exact fun p => p.optical.optical_near.mono fun _ hx => hx.raised_N i j
    exact fun p => (region_open.eventually_mem p.inside).mono fun _ hx =>
      (Spherical.frame hx).raised_N i j
  · apply RClose.congr ((rotation hm i j 0).neg.div 2)
    · exact fun p => p.optical.optical_near.mono fun _ hx => hx.raised_L i j
    exact fun p => (region_open.eventually_mem p.inside).mono fun _ hx =>
      (Spherical.frame hx).raised_L i j
  apply RClose.congr (rotation hm i j k)
  · exact fun p => p.optical.optical_near.mono fun _ hx => hx.raised_e i j hk
  exact fun p => (region_open.eventually_mem p.inside).mono fun _ hx =>
    (Spherical.frame hx).raised_e i j hk

def cartan (M : Lorentz) (E : Tetrad) (i j k l : Slot) (x : Vec) :=
  D (E i x) (rot M E j l k) x - D (E j x) (rot M E i l k) x -
    (∑ a, (raised M E x i j a - raised M E x j i a) * rot M E a l k x) -
    (∑ a, raised M E x i k a * rot M E j l a x) +
    (∑ a, raised M E x j k a * rot M E i l a x)

theorem cartan_eq {M : Lorentz} {E : Tetrad} {x : Vec} (h : FrameTwo M E x)
    (i j k l : Slot) : components M E x i j k l = cartan M E i j k l x := by
  unfold cartan
  linear_combination -(h.rotation i j l k)

theorem derivatives (hm : m+2 ≤ n) (i j k l : Slot) :
    RClose (base n) m (fun p x => D (p.E i x) (rot p.M p.E j k l) x)
      (fun _ x => D (field i x) (rot spacetime field j k l) x) :=
  RClose.along (rotation hm j k l) (fun a => (frame n i a).of_le (by omega))

theorem curvature (hm : m+2 ≤ n) (i j k l : Slot) :
    RClose (base n) m (fun p x => components p.M p.E x i j k l)
      (fun _ x => components spacetime field x i j k l) := by
  have hs : m+1 ≤ n := by omega
  have hh : RClose (base n) m (fun p => cartan p.M p.E i j k l)
      (fun _ => cartan spacetime field i j k l) := by
    unfold cartan
    apply RClose.add
    · apply RClose.sub
      · apply RClose.sub
        · exact (derivatives hm i j l k).sub (derivatives hm j i l k)
        apply RClose.sum
        exact fun a _ => ((raised_cmp hs i j a).sub (raised_cmp hs j i a)).mul (rotation hs a l k)
      apply RClose.sum
      exact fun a _ => (raised_cmp hs i k a).mul (rotation hs j l a)
    apply RClose.sum
    exact fun a _ => (raised_cmp hs j k a).mul (rotation hs i l a)
  apply RClose.congr hh
  · exact fun p => p.optical.optical_near.mono fun _ hx => cartan_eq hx.toFrameTwo i j k l
  exact fun p => (region_open.eventually_mem p.inside).mono fun _ hx =>
    cartan_eq (Spherical.frame hx) i j k l

theorem null_cmp (hm : m+2 ≤ n) (i : Fin 5) :
    Close (base n) m (fun p x => W p.M p.E x i) (fun _ x => W spacetime field x i) := by
  have hh (a b : Blade) : RClose (base n) m
      (fun p x => blade (components p.M p.E x) a b)
      (fun _ x => blade (components spacetime field x) a b) :=
    curvature hm _ _ _ _
  fin_cases i
  · exact (hh 1 1).complex (hh 1 2)
  · exact ((hh 0 1).div 2).complex ((hh 0 2).div 2)
  · exact ((hh 0 0).div 4).complex ((hh 0 5).div 2)
  · exact ((hh 0 3).neg.div 2).complex ((hh 0 4).div 2)
  exact (hh 3 3).complex (hh 3 4).neg

theorem weyl (hm : m+2 ≤ n) (i : Fin 5) :
    Close (base n) m (fun p x => W p.M p.E x i) (fun _ _ => 0) := by
  apply (null_cmp hm i).congr (fun _ => EventuallyEq.rfl)
  exact fun p => (region_open.eventually_mem p.inside).mono fun _ hx =>
    (Reference.curvature_zero hx i).symm

end Trial
end Vacuum.Geometry.Spin.Spherical.Launch
