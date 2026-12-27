module

public import Vacuum.Geometry.WedgeRecovery
public import Vacuum.Geometry.RoundDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Exact domains for the shell estimate. The strip is cut out by
αv ≤ u ≤ βv on the two compact angular squares with 1 ≤ v ≤ 2.
The full band reaches the initial collar and contains both the
working join at 1/5 and the overlap through 1/3.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.RatioBand

open Set Shell

def start (a : ℝ) : Vec := ![a,1,-1,-1]

def stop (b : ℝ) : Vec := ![b,2,1,1]

def strip (a b : ℝ) := Wedge.ratio.strip (start a) (stop b)

def full := strip (-1) (1/3)

variable {a b u v : ℝ} {x : Vec}

theorem range (h : a ≤ b) : Wedge.ratio.Range (start a) (stop b) := by
  constructor
  · intro i
    fin_cases i <;> simp [start,stop,h]
  · intro v hv
    have he : 1 < v := hv.1
    simp [Wedge.ratio]
    linarith

theorem width (x : Vec) : Wedge.ratio.width x = x 1 := by simp [Wedge.width,Wedge.ratio]

theorem strip_iff :
    x ∈ strip a b ↔ x 1 ∈ Icc (1:ℝ) 2 ∧ x 0/x 1 ∈ Icc a b ∧
      x 2 ∈ Icc (-1:ℝ) 1 ∧ x 3 ∈ Icc (-1:ℝ) 1 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hp : 0 < y 1 := zero_lt_one.trans_le (show (1:ℝ) ≤ y 1 from hy.1 1)
    rw [Wedge.map_one,Wedge.map_zero,width,mul_div_cancel_right₀ _ hp.ne']
    exact ⟨⟨hy.1 1,hy.2 1⟩,⟨hy.1 0,hy.2 0⟩,⟨hy.1 2,hy.2 2⟩,⟨hy.1 3,hy.2 3⟩⟩
  · rintro ⟨hv,hs,h₂,h₃⟩
    let y : Vec := ![x 0/x 1,x 1,x 2,x 3]
    have hp := (zero_lt_one.trans_le hv.1).ne'
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact hs.1
      · exact hv.1
      · exact h₂.1
      · exact h₃.1
    · intro i
      fin_cases i
      · exact hs.2
      · exact hv.2
      · exact h₂.2
      · exact h₃.2
    · funext i
      fin_cases i
      · exact (congrArg ((y 0) * ·) (width y)).trans (div_mul_cancel₀ _ hp)
      · rfl
      · rfl
      · rfl

theorem compact (a b : ℝ) : IsCompact (strip a b) := Wedge.ratio.strip_compact ..

theorem subset (ha : -1 ≤ a) (hb : b ≤ 1/3) : strip a b ⊆ full := by
  intro y hy
  obtain ⟨hv,hs,h₂,h₃⟩ := strip_iff.mp hy
  exact strip_iff.mpr ⟨hv,⟨ha.trans hs.1,hs.2.trans hb⟩,h₂,h₃⟩

theorem join : strip (-1) (1/5) ⊆ full := subset le_rfl (by norm_num)

theorem tile (hv : v ∈ Icc (1:ℝ) 2) (hs : u/v ∈ Icc a b) :
    Round.onTile (strip a b) u v := by
  intro z hz
  exact strip_iff.mpr ⟨hv,hs,⟨hz.1 0,hz.2 0⟩,⟨hz.1 1,hz.2 1⟩⟩

theorem bounds (h : x ∈ full) :
    x 1 ∈ Icc (1:ℝ) 2 ∧ x 0/x 1 ≤ 1/3 ∧ |x 0/x 1| ≤ 1 := by
  obtain ⟨hv,hs,_⟩ := strip_iff.mp h
  exact ⟨hv,hs.2,abs_le.mpr ⟨hs.1,hs.2.trans (by norm_num)⟩⟩

theorem included : full ⊆ patch := by
  intro y hy
  obtain ⟨hv,hs,_⟩ := bounds hy
  have hp := zero_lt_one.trans_le hv.1
  have hh := (div_le_iff₀ hp).mp hs
  exact ⟨show 0 < y 1-y 0 from by linarith,hp⟩

theorem annulus (h : x ∈ full) (hn : x 0 ≠ 0) : Annular x := by
  obtain ⟨hv,hs,hw⟩ := bounds h
  exact ⟨hv,div_ne_zero hn (zero_lt_one.trans_le hv.1).ne',hs,hw⟩

theorem front (ha : a ≤ 0) (hb : 0 ≤ b) : strip a 0 ∪ strip 0 b ⊆ strip a b := by
  intro y hy
  rcases hy with hy|hy
  · obtain ⟨hv,hs,he⟩ := strip_iff.mp hy
    exact strip_iff.mpr ⟨hv,⟨hs.1,hs.2.trans hb⟩,he⟩
  · obtain ⟨hv,hs,he⟩ := strip_iff.mp hy
    exact strip_iff.mpr ⟨hv,⟨ha.trans hs.1,hs.2⟩,he⟩

end Vacuum.Geometry.Spin.Spherical.Calc.RatioBand
