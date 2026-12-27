module

public import Vacuum.Geometry.FrameResolve
public import Vacuum.Cap.Atlas
import Mathlib.Tactic.Positivity

/-! Reconstruction of bounded coordinate jets of the physical metric
and the normalized frame needed for nondegeneracy of the limit. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Resolve

open Ordinary Filter Set Shell
open scoped Topology

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {K : Set Vec} {k : ℕ}

theorem entries (e : ∀ i j, Ordinary k (fun n x => E n i x j) K)
    (hc : ∀ᶠ n in atTop, ∀ x ∈ K, 1/128 ≤ Spin.cross (E n) x)
    (hh : ∀ᶠ n in atTop, ∀ x ∈ K, NormalizedAt (M n) (E n) x ∧
      ∀ᶠ y in 𝓝 x, E n 0 y = axis 0) (i j : Slot) :
    Ordinary k (fun n => Cap.entry (M n) i j) K := by
  have hz : Ordinary k (fun n => Spin.cross (E n)) K :=
    ((e 2 2).mul (e 3 3)).sub ((e 2 3).mul (e 3 2))
  have hi := hz.inverse (a:=1/128) (by norm_num)
    (hc.mono fun _ h _ hx => (h _ hx).trans (le_abs_self _))
  have hr (a : Vec) (s : Slot) : Ordinary k (fun n => residual (E n) a s) K :=
    (constant _).sub ((constant _).mul (e _ s))
  have h₂ (a : Vec) : Ordinary k (fun n => first (E n) a) K :=
    (((hr a 2).mul (e 3 3)).sub ((hr a 3).mul (e 3 2))).mul hi
  have h₃ (a : Vec) : Ordinary k (fun n => second (E n) a) K :=
    (((e 2 2).mul (hr a 3)).sub ((e 2 3).mul (hr a 2))).mul hi
  have h₀ (a : Vec) : Ordinary k (fun n => incoming (E n) a) K :=
    ((hr a 0).sub ((h₂ a).mul (e 2 0))).sub ((h₃ a).mul (e 3 0))
  have hm (a b : Vec) : Ordinary k (fun n => metric (E n) a b) K :=
    (((h₂ a).mul (h₂ b)).add ((h₃ a).mul (h₃ b))).sub
      ((constant _).mul (((h₀ a).mul (constant _)).add ((constant _).mul (h₀ b))))
  apply (hm (axis i) (axis j)).congr
  filter_upwards [hc,hh] with n hn hn' x hx
  exact germ _ _ (hn' _ hx).1 (hn' _ hx).2 (ne_of_gt
    ((by norm_num : (0 : ℝ) < 1/128).trans_le (hn _ hx)))

theorem bounded (e : ∀ i j, Ordinary k (fun n x => E n i x j) K)
    (h : ∀ᶠ n in atTop, ∀ x ∈ K, NormalizedAt (M n) (E n) x) :
    Cap.FrameBound M K := by
  apply Cap.FrameBound.of_null (E:=E) (h.mono fun _ hn _ hx => (hn _ hx).here)
  choose A hA ha using fun i j => (e i j).value
  let B : ℝ := ∑ i, ∑ j, A i j
  have hb (i j) : A i j ≤ B :=
    (Finset.single_le_sum (fun l _ => hA i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun l => ∑ j, A l j)
        (fun l _ => Finset.sum_nonneg fun m _ => hA l m) (Finset.mem_univ i))
  have hp := (hA 0 0).trans (hb 0 0)
  intro x hx
  refine ⟨B,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ha i))] with n hn i
  exact (pi_norm_le_iff_of_nonneg hp).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact (hn i j _ hx).trans (hb i j)

end Vacuum.Geometry.Spin.Spherical.Calc.Resolve
