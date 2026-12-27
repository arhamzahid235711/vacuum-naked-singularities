module

public import Vacuum.Repair.SpaceLimit

/-!
# Joint differentiability of every spatial derivative in the open spacetime slab
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

abbrev Event := ℝ × Space

def slab (T : ℝ) : Set Event := {z | |z.1| < T}

def combine (b : ℝ) (a : Shift) : Event →L[ℝ] ℝ :=
  b • ContinuousLinearMap.fst ℝ ℝ Space +
    ∑ i, a i • (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Space)

lemma combine_apply (b : ℝ) (a : Shift) (z : Event) :
    combine b a z = z.1*b + spatialLinear a z.2 := by
  simp [combine,spatialLinear,Index,Fin.sum_univ_three,mul_comm b]

lemma slab_open (T : ℝ) : IsOpen (slab T) := isOpen_lt continuous_fst.abs continuous_const

lemma slab_near {T : ℝ} {z : Event} (hz : z ∈ slab T) : ∀ᶠ y in 𝓝 z, y ∈ slab T :=
  (slab_open _).mem_nhds hz

variable {T : ℝ} {F G : Fields (Tick T)} {z : Event}

def lifted (F : Fields (Tick T)) (z : Event) := extract F z.1 z.2

lemma simultaneous_error {A B C D t r u v b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hu : |u| ≤ A*t^2) (hv : |v| ≤ B*r^2) (hb : |b| ≤ C*r)
    (ht : |t| ≤ D) (hx : r ≤ D) :
    |u + v + t*b| ≤ (A+B+C)*D^2 := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,add_mul,add_mul]
  apply add_le_add
  · apply (abs_add_le _ _).trans
    exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (ht.trans (le_abs_self _))) hA))
      (hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hx _) hB))
  apply (mul_le_mul ht (hb.trans (mul_le_mul_of_nonneg_left hx hC))
    (abs_nonneg _) hD).trans
  exact le_of_eq (by ring)

theorem combined_derivative (hf : Steady F) (hg : Steady G)
    (hf₀ : ThroughZero F) (hg₀ : ThroughZero G) (w : Word)
    (law : DifferenceLaw (partJet w F) (partJet w G)) (hz : z ∈ slab T) :
    HasFDerivAt (lifted (partJet w F))
      (combine (lifted (partJet w G) z) (fun i => lifted (partJet (i::w) F) z)) z := by
  obtain ⟨A,hA,ha⟩ := law.limit_taylor (hf w) (hg w) (hf₀.jet w) (hg₀.jet w)
  obtain ⟨B,hB,hb⟩ := hf.space_taylor w
  obtain ⟨C,hC,hc⟩ := hg.extract_lip w
  apply quadratic_derivative (A := A+B+C)
  have hs : ∀ᶠ y : Event in 𝓝 z, SameSide z.1 y.1 :=
    (continuous_fst.continuousAt (x := z)).eventually (same_side_near z.1)
  filter_upwards [slab_near hz,hs] with y hy he
  change |z.1| < T at hz
  change |y.1| < T at hy
  have he' : SameSide y.1 z.1 := by
    obtain ⟨d,h1,h2⟩ := he
    exact ⟨d,h2,h1⟩
  have hy' : |y.1-z.1| ≤ ‖y-z‖ := norm_fst_le (y-z)
  have hh := simultaneous_error hA hB hC (norm_nonneg (y-z)) (norm_nonneg _)
    (ha y.1 z.1 hy.le hz.le he' y.2) (hb z.1 hz.le y.2 z.2)
    (hc z.1 hz.le y.2 z.2) hy' (norm_snd_le (y-z))
  rw [combine_apply,Prod.fst_sub,Prod.snd_sub]
  unfold lifted
  exact (le_of_eq (congrArg abs (by ring))).trans hh

end Wave
end Vacuum.Repair
