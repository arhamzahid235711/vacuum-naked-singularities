module

public import Vacuum.Repair.VacuumLaunch
public import Vacuum.Cylinder.ChartLaunch

/-!
# A smooth integral linearization at zero amplitude with spacetime parameters
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

def vertical (i : ι) : State ι := by
  classical
  exact Pi.single i 1

def segment (z : X × State ι) (t : ℝ) : X × State ι := (z.1,t • z.2)

def integrand (f : X × State ι → ℝ) (i : ι) (z : X × State ι) (t : ℝ) :=
  fderiv ℝ f (segment z t) (0,vertical i)

def row (f : X × State ι → ℝ) (i : ι) (z : X × State ι) :=
  ∫ t in Ioc (0:ℝ) 1, integrand f i z t

variable {f : X × State ι → ℝ} {z : X × State ι} {p : X} {t r : ℝ}

lemma vertical_sum (u : State ι) :
    (∑ i, u i • ((0,vertical i) : X × State ι)) = (0,u) := by
  classical
  let L : State ι →ₗ[ℝ] X × State ι := LinearMap.inr ℝ X _
  have he : (∑ i, u i • vertical i) = u := by
    ext j
    simp [vertical,Pi.single_apply]
  have hh := congrArg L he
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh

omit [NormedSpace ℝ X] in
lemma segment_in (hz : z ∈ ball (p,0) r) (ht : t ∈ Icc (0:ℝ) 1) :
    segment z t ∈ ball (p,0) r := by
  rw [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] at hz ⊢
  refine ⟨hz.1,?_⟩
  change ‖t • z.2‖ < r
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz.2

lemma segment_smooth : ContDiff ℝ ∞ (Function.uncurry (segment (X:=X) (ι:=ι))) :=
  (contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))

lemma integrand_smooth (i : ι) (hf : ContDiffAt ℝ ∞ f (segment z t)) :
    ContDiffAt ℝ ∞ (Function.uncurry (integrand f i)) (z,t) :=
  (((hf.fderiv_right (m:=∞) (by simp)).comp (f:=Function.uncurry segment)
    (z,t) segment_smooth.contDiffAt).clm_apply contDiffAt_const)

lemma integrand_continuous (i : ι) (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (segment z t)) :
    ContinuousOn (integrand f i z) (Icc (0:ℝ) 1) := by
  intro t ht
  exact ((integrand_smooth i (hf t ht)).continuousAt.comp (f:=fun u : ℝ => (z,u))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

lemma row_smooth (i : ι) (hf : ∀ z ∈ ball (p,0) r, ContDiffAt ℝ ∞ f z)
    (hz : z ∈ ball (p,0) r) : ContDiffAt ℝ ∞ (row f i) z := by
  have hh : ContDiffOn ℝ ∞ (Function.uncurry (integrand f i))
      (ball (p,0) r ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨w,t⟩ hw
    exact (integrand_smooth i (hf _ (segment_in hw.1 hw.2))).contDiffWithinAt
  have ht : volume (Ioc (0:ℝ) 1) ≠ ⊤ := by simp
  exact (ContDiffOn.parametric_integral (f:=integrand f i) isOpen_ball isCompact_Icc
    Ioc_subset_Icc_self hh ht).contDiffAt (isOpen_ball.mem_nhds hz)

end LocalWave
end Vacuum.Repair
