module

public import Vacuum.Cap.Jet
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
A single extraction on the physical atlas. Neither a uniform starting index
for the estimates on all tiles nor a common compact angular chart is needed.
The countable index can encode a dyadic scale, chart, field and ordered word.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

/-- Scalar equicontinuity on the tail, locally in one physical chart. -/
structure Oscillation (f : ℕ → Vec → ℝ) (U : Set Vec) : Prop where
  size : ∀ x ∈ U, ∃ A, ∀ᶠ n in atTop, |f n x| ≤ A
  osc : ∀ x ∈ U, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ y ∈ U, dist x y < δ → dist (f n x) (f n y) < ε

private theorem sample {ι : Type*} [Countable ι] (u : ℕ → ι → ℝ)
    (hu : ∀ i, ∃ A, ∀ᶠ n in atTop, |u n i| ≤ A) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, CauchySeq (fun n => u (σ n) i) := by
  have hu' (i : ι) : BddAbove (range fun n => |u n i|) :=
    Filter.IsBoundedUnder.bddAbove_range (hu i)
  choose M hM using hu'
  have hcomp : IsCompact (univ.pi (fun i => Icc (-(M i)) (M i))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hin (n : ℕ) : u n ∈ univ.pi (fun i => Icc (-(M i)) (M i)) :=
    fun i _ => abs_le.mp (hM i (mem_range_self n))
  obtain ⟨a, _, σ, hσ, hlim⟩ := hcomp.tendsto_subseq hin
  exact ⟨σ, hσ, fun i => (tendsto_pi_nhds.mp hlim i).cauchySeq⟩

private theorem Oscillation.lift {f : ℕ → Vec → ℝ} {U : Set Vec}
    (h : Oscillation f U) {s : Set U} (hd : Dense s)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hs : ∀ y ∈ s, CauchySeq (fun n => f (σ n) y))
    (x : Vec) (hx : x ∈ U) : CauchySeq (fun n => f (σ n) x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hosc⟩ := h.osc x hx (ε/3) (by positivity)
  obtain ⟨y, hy, hxy⟩ := hd.exists_dist_lt ⟨x,hx⟩ hδ
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually hosc)
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.1 (hs y hy) (ε/3) (by positivity)
  refine ⟨max K L, fun m hm n hn => ?_⟩
  have e := hK m (le_of_max_le_left hm) y y.2 hxy
  have g := hK n (le_of_max_le_left hn) y y.2 hxy
  have b := hL m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  change dist (f (σ m) x) (f (σ n) x) < ε
  refine lt_of_le_of_lt (dist_triangle4 (f (σ m) x) (f (σ m) y) (f (σ n) y)
    (f (σ n) x)) ?_
  rw [dist_comm (f (σ n) y)]
  linarith

private theorem Oscillation.localLimit {f : ℕ → Vec → ℝ} {U : Set Vec}
    (h : Oscillation f U) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hc : ∀ x ∈ U, CauchySeq (fun n => f (σ n) x)) :
    ∃ g, TendstoLocallyUniformlyOn (fun n => f (σ n)) g atTop U := by
  classical
  choose a ha using fun x hx => cauchySeq_tendsto_of_complete (hc x hx)
  let g (x : Vec) := if hx : x ∈ U then a x hx else 0
  have ht (x : Vec) (hx : x ∈ U) : Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x)) :=
    by simpa only [g, dite_eq_left hx] using ha x hx
  refine ⟨g, Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_⟩
  obtain ⟨δ,hδ,hosc⟩ := h.osc x hx (ε/3) (by positivity)
  have H := hσ.tendsto_atTop.eventually hosc
  refine ⟨U ∩ Metric.ball x δ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ), ?_⟩
  filter_upwards [H, Metric.tendsto_nhds.1 (ht x hx) (ε/3) (by positivity)] with n hn hn'
  intro y hy
  have hxy : dist x y < δ := by rw [dist_comm]; exact hy.2
  have hg : dist (g x) (g y) ≤ ε/3 :=
    le_of_tendsto ((ht x hx).dist (ht y hy.1))
      (H.mono fun _ H' => (H' y hy.1 hxy).le)
  refine lt_of_le_of_lt (dist_triangle4 (g y) (g x) (f (σ n) x) (f (σ n) y)) ?_
  rw [dist_comm (g y), dist_comm (g x) (f (σ n) x)]
  linarith [hn y hy.1 hxy]

/-- One subsequence and all component limits, including common traces. -/
theorem atlasSubsequence {ι : Type*} [Countable ι]
    (f : ℕ → ι → Vec → ℝ) (U : ι → Set Vec)
    (h : ∀ i, Oscillation (fun n => f n i) (U i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ι → Vec → ℝ,
      ∀ i, TendstoLocallyUniformlyOn (fun n => f (σ n) i) (g i) atTop (U i) := by
  choose s hs hd using fun i => TopologicalSpace.exists_countable_dense (U i)
  have : ∀ i, Countable (s i) := fun i => (hs i).to_subtype
  let u (n : ℕ) (p : Σ i, s i) := f n p.1 p.2.1
  obtain ⟨σ,hσ,hc⟩ := sample u fun p => (h p.1).size p.2.1 p.2.1.2
  choose g hg using fun i => (h i).localLimit hσ
    ((h i).lift (hd i) hσ fun y hy => hc ⟨i, y, hy⟩)
  exact ⟨σ,hσ,g,hg⟩

end Vacuum.Cap
