module

public import Vacuum.Cap.TrackCalculus

/-! Synthesis of coordinate arrays and transfer of moving directional derivatives. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

namespace Track

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {y : ℕ → Vec} {x : Vec}
    {F G : ℕ → Vec → E} {f g : Vec → E}

theorem sum {ι : Type*} {F : ι → ℕ → Vec → E} {f : ι → Vec → E}
    (s : Finset ι) (h : ∀ i ∈ s, Track k y x (F i) (f i)) :
    Track k y x (fun j z => ∑ i ∈ s, F i j z) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (k:=k) (y:=y) (x:=x) (0:E))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem columns {A : ℕ → Vec → Vec →L[ℝ] E} {a : Vec → Vec →L[ℝ] E}
    (h : ∀ i, Track k y x (fun j z => A j z (axis i)) (fun z => a z (axis i))) :
    Track k y x A a := by
  have ht := sum Finset.univ (fun i _ =>
    (h i).linear (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Vec E (coord i)))
  change Track k y x (fun j z => byColumns fun i => A j z (axis i))
    (fun z => byColumns fun i => a z (axis i)) at ht
  simpa only [byColumns_eval] using ht

theorem vector {A : ℕ → Vec → Vec} {a : Vec → Vec}
    (h : ∀ i, Track k y x (fun j z => A j z i) (fun z => a z i)) : Track k y x A a := by
  have ht := sum Finset.univ (fun i _ =>
    (h i).linear (ContinuousLinearMap.toSpanSingleton ℝ (axis i)))
  change Track k y x (fun j z => ∑ i, A j z i • axis i)
    (fun z => ∑ i, a z i • axis i) at ht
  simpa only [vec_expand] using ht

theorem diff (h : Track (k+1) y x F f) :
    Track k y x (fun j => fderiv ℝ (F j)) (fderiv ℝ f) :=
  columns h.axisD

theorem moving {A : ℕ → Vec → Vec} {a : Vec → Vec} (h : Track (k+1) y x F f)
    (u : Track k y x A a) :
    Track k y x (fun j z => D (A j z) (F j) z) (fun z => D (a z) f z) :=
  h.diff.apply u

theorem mul {T : Type*} [NormedRing T] [NormedAlgebra ℝ T]
    {F G : ℕ → Vec → T} {f g : Vec → T} (h : Track k y x F f) (r : Track k y x G g) :
    Track k y x (fun j z => F j z * G j z) (fun z => f z * g z) :=
  (h.linear (ContinuousLinearMap.mul ℝ T)).apply r

theorem cplx {F : ℕ → Vec → ℝ} {f : Vec → ℝ} (h : Track k y x F f) :
    Track k y x (fun j z => (F j z : ℂ)) (fun z => (f z : ℂ)) :=
  h.linear Complex.ofRealCLM

end Track
end Vacuum.Cap
