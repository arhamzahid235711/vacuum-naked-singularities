module

public import Vacuum.Band.Optical

/-!
# Finitely many angular patches

The same finite number of estimates works for all sufficiently late
repairs. The patches can use different orthonormal sky bases. Duplicating
a generator is harmless for the suprema once the transition law is
verified.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band

open Geometry Optical

variable {J D V : Type*} [TopologicalSpace J] [DiscreteTopology J]
  [TopologicalSpace D] [TopologicalSpace V]

theorem patch_continuous {F : J → D × ℝ → V}
    (h : ∀ j, ContinuousOn (F j) (cyl D)) :
    ContinuousOn (fun z : (J × D) × ℝ => F z.1.1 (z.1.2,z.2)) (cyl (J × D)) := by
  apply continuousOn_of_locally_continuousOn
  intro x _
  let S := (fun z : (J × D) × ℝ => z.1.1) ⁻¹' {x.1.1}
  refine ⟨S, (isOpen_discrete _).preimage continuous_fst.fst,rfl,?_⟩
  have hp : Continuous (fun z : (J × D) × ℝ => (z.1.2,z.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  refine ((h x.1.1).comp hp.continuousOn (s := cyl (J × D) ∩ S)
    (fun z hz => mem_cyl z.1.2 hz.1.2)).congr ?_
  intro z hz
  exact congrArg (fun j => F j (z.1.2,z.2)) (show z.1.1 = x.1.1 from hz.2)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type*} {l : Filter ι}
  {K : Set X} {A L σ : ℝ} {d : ι → J → X → ℝ} {c : J → X → ℝ}
  {G : ι → J → ℝ × X → Profile} {g : J → ℝ × X → Profile}

def rays (K : Set X) (g : J → ℝ × X → Profile) (q : J × ↥K) :=
  chartRays K (g q.1) q.2

def Cover (l : Filter ι) (K : Set X) (A L σ : ℝ) (d : ι → J → X → ℝ)
    (c : J → X → ℝ) (G : ι → J → ℝ × X → Profile) (g : J → ℝ × X → Profile) : Prop :=
  ∀ j, Profiles l K A L σ (fun i => d i j) (c j) (fun i => G i j) (g j)

namespace Cover

theorem family (h : Cover l K A L σ d c G g) : Family (rays K g) :=
  ⟨fun q => (h q.1).limits.regular q.2,
    patch_continuous (fun j => (h j).limits.continuous),
    fun q => (h q.1).limits.positive q.2⟩

theorem families (h : Cover l K A L σ d c G g) (i : ι) : Family (rays K (G i)) :=
  ⟨fun q => ((h q.1).approx i).regular q.2,
    patch_continuous (fun j => ((h j).approx i).continuous),
    fun q => ((h q.1).approx i).positive q.2⟩

theorem second (h : Cover l K A L σ d c G g) (i : ι) :
    ContinuousOn (seconds (rays K (G i))) (cyl (J × ↥K)) :=
  patch_continuous (fun j => ((h j).members i).seconds_cont)


variable [Finite J] [Nonempty J]

omit [Nonempty J] [TopologicalSpace J] [DiscreteTopology J] in
theorem uniform (h : Cover l K A L σ d c G g) :
    TendstoUniformlyOn (fun i => jets (rays K (G i))) (jets (rays K g)) l (cyl (J × ↥K)) := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_)
  filter_upwards [eventually_all.mpr
    (fun j => Metric.tendstoUniformlyOn_iff.mp (h j).uniform ε he)] with i hi z hz
  exact hi z.1.1 (z.1.2,z.2) (mem_cyl _ hz.2)

def tube (h : Cover l K A L σ d c G g) : Tube l (fun i => rays K (G i)) (rays K g) σ where
  z i x := d i x.1 x.2.val
  d x := c x.1 x.2.val
  C := A
  R := 1
  positive := (h (Classical.arbitrary J)).estimates.gradient.ref.pos
  size := (h (Classical.arbitrary J)).estimates.gradient.ref.nonneg
  width := zero_lt_one
  approx := by
    filter_upwards [eventually_all.mpr (fun j => (h j).tube.approx)] with i hi q
    exact hi q.1 q.2
  limit q := (h q.1).tube.limit q.2
  moves := by
    intro r hr
    filter_upwards [eventually_all.mpr (fun j => (h j).tube.moves r hr)] with i hi q
    exact hi q.1 q.2
  away := by
    intro r hr ε he
    filter_upwards [eventually_all.mpr (fun j => (h j).tube.away r hr ε he)] with i hi q
    exact hi q.1 q.2

end Cover
end Vacuum.Band
