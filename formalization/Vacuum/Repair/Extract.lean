module

public import Vacuum.Repair.Refinement

/-!
# Passing the uniform time estimates to the two-sided limit
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

open Direction

variable {T t u : ℝ} {F G : Fields (Tick T)}

def ThroughZero (F : Fields (Tick T)) : Prop :=
  ∀ (h : 0 ≤ T) (n : ℕ) (d e : Direction), F ⟨d.mesh n,0,by simpa using h⟩ =
    F ⟨e.mesh n,0,by simpa using h⟩

def extract (F : Fields (Tick T)) (t : ℝ) : Scalar := fun x =>
  if ht : |t| ≤ T then
    limUnder (refining : Filter ℕ) (fun n => F ((ofTime t).locate n ht) x)
  else 0

lemma ThroughZero.jet (h : ThroughZero F) (w : Word) : ThroughZero (partJet w F) :=
  fun ht n d e => congrArg (Vacuum.Repair.jet w) (h ht n d e)

lemma ThroughZero.locate_eq (h : ThroughZero F) (ht : |t| ≤ T) (n : ℕ) (d : Direction)
    (hd : d.aligns t) : F (d.locate n ht) = F ((ofTime t).locate n ht) := by
  by_cases he : t = 0
  · subst t
    simpa only [locate,count_zero] using h (by simpa using ht) n d (ofTime 0)
  rw [unique hd he]

lemma SupBound.extract_tends (h : SupBound F) (ht : |t| ≤ T) (x : Space) :
    Tendsto (fun n => F ((ofTime t).locate n ht) x) (refining : Filter ℕ)
      (𝓝 (extract F t x)) := by
  obtain ⟨A,_,ha⟩ := h.estimate
  rw [extract,dite_eq_left ht]
  exact compact_limit (A := A) (fun n => ha _ _)

lemma SupBound.aligned_tends (h : SupBound F) (h₀ : ThroughZero F)
    (ht : |t| ≤ T) (x : Space) {d : Direction} (hd : d.aligns t) :
    Tendsto (fun n => F (d.locate n ht) x) (refining : Filter ℕ) (𝓝 (extract F t x)) :=
  (h.extract_tends ht x).congr' (.of_forall fun n => congrFun (h₀.locate_eq ht n d hd).symm x)

theorem StepBound.time_lip (h : StepBound F) (h₀ : ThroughZero F) :
    ∃ C ≥ (0:ℝ), ∀ t u : ℝ, |t| ≤ T → |u| ≤ T → SameSide t u → ∀ x,
      |extract F t x-extract F u x| ≤ C * |t-u| := by
  obtain ⟨C,hC,hb⟩ := h.lipschitz
  refine ⟨C,hC,fun t u ht hu he x => ?_⟩
  obtain ⟨d,hd,hd'⟩ := he
  have he' : |t-u| = abs (|t| - |u|) := by
    calc
      _ = abs (d.s * |t| - d.s * |u|) := by rw [show d.s * |t| = t from hd,show d.s * |u| = u from hd']
      _ = _ := by rw [← mul_sub,abs_mul,d.unit,one_mul]
  rw [he']
  exact le_of_tendsto_of_tendsto'
    (((h.aligned_tends h₀ ht x hd).sub (h.aligned_tends h₀ hu x hd')).abs)
    (((gridTime_tends t).sub (gridTime_tends u)).abs.const_mul C)
    fun n => hb (d.mesh n) (count n t) (count n u) ((gridTime_le n t).trans ht)
      ((gridTime_le n u).trans hu) x

theorem DifferenceLaw.limit_taylor (h : DifferenceLaw F G)
    (hf : StepBound F) (hg : StepBound G) (hf₀ : ThroughZero F) (hg₀ : ThroughZero G) :
    ∃ C ≥ (0:ℝ), ∀ t u : ℝ, |t| ≤ T → |u| ≤ T → SameSide t u → ∀ x,
      |extract F t x-extract F u x-(t-u)*extract G u x| ≤ C*(t-u)^2 := by
  obtain ⟨C,hC,hb⟩ := h.taylor hg
  refine ⟨C,hC,fun t u ht hu he x => ?_⟩
  obtain ⟨d,hd,hd'⟩ := he
  have he' : d.s * (|t|-|u|) = t-u := by rw [mul_sub,show d.s * |t| = t from hd,show d.s * |u| = u from hd']
  have hsq : (t-u)^2 = (|t|-|u|)^2 := by
    rw [← he',mul_pow,← sq_abs d.s,d.unit,one_pow,one_mul]
  have hh := ((gridTime_tends t).sub (gridTime_tends u)).const_mul d.s
  rw [he'] at hh
  rw [hsq]
  exact le_of_tendsto_of_tendsto'
    ((((hf.aligned_tends hf₀ ht x hd).sub (hf.aligned_tends hf₀ hu x hd')).sub
      (hh.mul (hg.aligned_tends hg₀ hu x hd'))).abs)
    ((((gridTime_tends t).sub (gridTime_tends u)).pow 2).const_mul C)
    fun n => hb (d.mesh n) (count n t) (count n u) ((gridTime_le n t).trans ht)
      ((gridTime_le n u).trans hu) x

end Wave
end Vacuum.Repair
