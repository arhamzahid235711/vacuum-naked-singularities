module

public import Vacuum.Geometry.RatioBand
public import Vacuum.Geometry.RayConnection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
The fixed ratio shells provide the same-side averaging width directly.
At an affine-time truncation the weaker zero-width reach condition
suffices for the outgoing primitive.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set

theorem Reached.lower {S : Set Vec} {a b : ℝ} (h : Reached S b) (ha : a ≤ b) :
    Reached S a := by
  intro x hx hn
  obtain ⟨r,R,hr,t,ht,hp,hh⟩ := h x hx hn
  exact ⟨r,R,⟨ha.trans hr.1,hr.2⟩,t,ht,hp,hh⟩

namespace RatioBand

theorem reached_positive {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : Reached (strip 0 b) b := by
  intro x hx hn
  obtain ⟨hv,hs,h₂,h₃⟩ := strip_iff.mp hx
  have hp := zero_lt_one.trans_le hv.1
  have ha : 0 ≤ x 0 := by simpa using (le_div_iff₀ hp).mp hs.1
  have hh := (div_le_iff₀ hp).mp hs.2
  let r : SignedRay := ⟨1,x 1,![x 2,x 3],abs_one⟩
  refine ⟨r,b*x 1,⟨le_mul_of_one_le_right hb.1 hv.1,
    (mul_le_of_le_one_left hp.le hb.2).trans hv.2⟩,x 0,⟨ha.lt_of_ne hn.symm,hh⟩,?_,?_⟩
  · funext i
    fin_cases i <;> simp [SignedRay.point,r]
  · intro t ht
    apply strip_iff.mpr
    refine ⟨hv,?_,h₂,h₃⟩
    change 1*t/x 1 ∈ Icc (0:ℝ) b
    rw [one_mul]
    exact ⟨div_nonneg ht.1 hp.le,(div_le_iff₀ hp).mpr ht.2⟩

theorem reached_negative {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0) : Reached (strip a 0) (-a) := by
  intro x hx hn
  obtain ⟨hv,hs,h₂,h₃⟩ := strip_iff.mp hx
  have hp := zero_lt_one.trans_le hv.1
  have ht : x 0 ≤ 0 := by simpa using (div_le_iff₀ hp).mp hs.2
  have hh := (le_div_iff₀ hp).mp hs.1
  let r : SignedRay := ⟨-1,x 1,![x 2,x 3],by norm_num⟩
  have hb : -a ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr ha.2,by linarith [ha.1]⟩
  refine ⟨r,(-a)*x 1,⟨le_mul_of_one_le_right hb.1 hv.1,
    (mul_le_of_le_one_left hp.le hb.2).trans hv.2⟩,-x 0,
      ⟨neg_pos.mpr (ht.lt_of_ne hn),by linarith⟩,?_,?_⟩
  · funext i
    fin_cases i <;> simp [SignedRay.point,r]
  · intro t ht
    apply strip_iff.mpr
    refine ⟨hv,?_,h₂,h₃⟩
    change -1*t/x 1 ∈ Icc a (0:ℝ)
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [ht.2]),
      div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hp.le⟩

theorem left_reached : Reached (strip (-1) 0) 1 := by
  simpa using reached_negative (a:=-1) ⟨le_rfl,by norm_num⟩

theorem right_reached : Reached (strip 0 (1/3)) (1/3) :=
  reached_positive ⟨by norm_num,by norm_num⟩

end RatioBand
end Vacuum.Geometry.Spin.Spherical.Calc
