module

public import Vacuum.Repair.TaylorMesh

/-!
# Signed meshes, a single ultrafilter of refinements and pointwise compactness
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def refining : Ultrafilter ℕ := Ultrafilter.of atTop

def pitch (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

lemma pitch_pos (n : ℕ) : 0 < pitch n := by unfold pitch; positivity

lemma pitch_small (n : ℕ) : pitch n ≤ 1 := by
  rw [pitch, div_le_one (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

theorem pitch_tends : Tendsto pitch (refining : Filter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)

lemma compact_limit {f : ℕ → ℝ} {A : ℝ} (h : ∀ n, |f n| ≤ A) :
    Tendsto f (refining : Filter ℕ) (𝓝 (limUnder (refining : Filter ℕ) f)) := by
  have he : (↑(Ultrafilter.map f refining) : Filter ℝ) ≤ 𝓟 (Icc (-A) A) := by
    rw [Ultrafilter.coe_map]
    exact tendsto_principal.mpr (.of_forall fun n => abs_le.mp (h n))
  obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds _ he
  have ht : Tendsto f (refining : Filter ℕ) (𝓝 y) := hy
  rwa [ht.limUnder_eq]

@[ext] structure Direction where
  s : ℝ
  unit : |s| = 1

namespace Direction

def forward : Direction := ⟨1,abs_one⟩
def reverse : Direction := ⟨-1,by norm_num⟩

def ofTime (t : ℝ) := if 0 ≤ t then forward else reverse

def aligns (d : Direction) (t : ℝ) := d.s * |t| = t

lemma aligns_time (t : ℝ) : (ofTime t).aligns t := by
  by_cases ht : 0 ≤ t
  · simp [aligns,ofTime,ht,forward,abs_of_nonneg ht]
  simp [aligns,ofTime,ht,reverse,abs_of_neg (lt_of_not_ge ht)]

lemma unique {d : Direction} {t : ℝ} (h : d.aligns t) (ht : t ≠ 0) : d = ofTime t := by
  have he : d.s = (ofTime t).s := mul_right_cancel₀ (abs_ne_zero.mpr ht)
    (h.trans (aligns_time t).symm)
  exact Direction.ext he

def mesh (d : Direction) (n : ℕ) : Mesh :=
  ⟨pitch n,d.s,pitch_pos n,pitch_small n,d.unit.le⟩

def count (n : ℕ) (t : ℝ) : ℕ := ⌊|t| / (pitch n)^2⌋₊

def gridTime (n : ℕ) (t : ℝ) := (count n t : ℝ) * (pitch n)^2

lemma gridTime_le (n : ℕ) (t : ℝ) : gridTime n t ≤ |t| := by
  have hp := pitch_pos n
  exact (le_div_iff₀ (by positivity : 0 < pitch n ^ 2)).mp (Nat.floor_le (by positivity))

lemma gridTime_ge (n : ℕ) (t : ℝ) : |t| - (pitch n)^2 ≤ gridTime n t := by
  have hp := pitch_pos n
  have hh : |t| < ((count n t:ℝ)+1)*pitch n ^2 :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  unfold gridTime
  linarith

theorem gridTime_tends (t : ℝ) :
    Tendsto (fun n => gridTime n t) (refining : Filter ℕ) (𝓝 |t|) := by
  have hl : Tendsto (fun n => |t| - pitch n^2) (refining : Filter ℕ) (𝓝 |t|) := by
    simpa using tendsto_const_nhds (x := |t|) |>.sub (pitch_tends.pow 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => gridTime_ge n t) (fun n => gridTime_le n t)

def locate {t T : ℝ} (d : Direction) (n : ℕ) (ht : |t| ≤ T) : Tick T :=
  ⟨d.mesh n,count n t,(gridTime_le n t).trans ht⟩

@[simp] lemma count_zero (n : ℕ) : count n 0 = 0 := by simp [count]

end Direction

def SameSide (t u : ℝ) := ∃ d : Direction, d.aligns t ∧ d.aligns u

lemma same_side_near (t : ℝ) : ∀ᶠ u in 𝓝 t, SameSide t u := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · filter_upwards [gt_mem_nhds ht] with u hu
    exact ⟨.reverse, by simp [Direction.aligns,Direction.reverse,abs_of_neg ht],
      by simp [Direction.aligns,Direction.reverse,abs_of_neg hu]⟩
  · subst t
    exact .of_forall fun u => ⟨_,by simp [Direction.aligns],Direction.aligns_time u⟩
  filter_upwards [lt_mem_nhds ht] with u hu
  exact ⟨.forward,by simp [Direction.aligns,Direction.forward,abs_of_pos ht],
    by simp [Direction.aligns,Direction.forward,abs_of_pos hu]⟩

end Wave
end Vacuum.Repair
