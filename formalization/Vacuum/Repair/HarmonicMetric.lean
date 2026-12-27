module

public import Vacuum.Repair.Signature

/-!
# The full Lorentz metric and inverse of a symmetric perturbation of Minkowski space
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

abbrev Four := Fin 4
abbrev Entry := Four × Four
abbrev Quads := State Entry

def mean (q : Quads) (i j : Four) := (q (i,j)+q (j,i))/2

def metric (q : Quads) : Bilinear := minkowski +
  ∑ i, ∑ j, mean q i j • (coord i).smulRight (coord j)

def upper (i j : Four) (q : Quads) := (metric q).inverse (coord j) i

lemma mean_symm (q : Quads) (i j : Four) : mean q i j = mean q j i := by
  simp [mean,add_comm]

lemma clm_sum_apply {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ι → X →L[ℝ] Y) (x : X) : (∑ i, f i) x = ∑ i, f i x :=
  map_sum (ContinuousLinearMap.apply ℝ Y x) f _

lemma metric_pair (q : Quads) (x y : Vec) :
    metric q x y = minkowski x y + ∑ i, ∑ j, mean q i j * (x i * y j) := by
  unfold metric
  rw [add_apply,add_apply]
  simp only [clm_sum_apply]
  rfl

@[simp] lemma metric_flat : metric 0 = minkowski := by
  ext x y
  simp [metric_pair,mean]

lemma metric_symm (q : Quads) (x y : Vec) : metric q x y = metric q y x := by
  rw [metric_pair,metric_pair,minkowski_symm,Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mean_symm,mul_comm (x j)]

lemma metric_entry (q : Quads) (i j : Four) :
    metric q (Vacuum.Geometry.axis i) (Vacuum.Geometry.axis j) =
      minkowski (Vacuum.Geometry.axis i) (Vacuum.Geometry.axis j) + mean q i j := by
  simp [metric_pair]

lemma smooth_metric : ContDiff ℝ ∞ metric := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have hs : ContDiff ℝ ∞ (fun q => mean q i j) :=
    ((contDiff_apply ℝ (fun _ : Entry => ℝ) (i,j)).add
      (contDiff_apply ℝ (fun _ : Entry => ℝ) (j,i))).div_const 2
  have he : (fun q => mean q i j • (coord i).smulRight (coord j)) =
      fun q => (coord i).smulRight (mean q i j • coord j) := by
    ext q x y
    change mean q i j * (x i * y j) = x i * (mean q i j * y j)
    ring
  rw [he]
  exact contDiff_const.smulRight (hs.smul_const (coord j))

lemma signature_near : ∀ᶠ q in 𝓝 (0 : Quads), Signature (metric q) :=
  signatures_near smooth_metric.continuous.continuousAt metric_flat metric_symm

lemma Signature.equiv {g : Bilinear} (h : Signature g) :
    ∃ e : Vec ≃L[ℝ] Covec, g = e.toContinuousLinearMap := by
  obtain ⟨E,hE⟩ := h
  refine ⟨(E.symm.trans minkowskiEquiv).trans
    (E.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)), ?_⟩
  ext u v
  change g u v = minkowski (E.symm u) (E.symm v)
  rw [← hE,E.apply_symm_apply,E.apply_symm_apply]

lemma Signature.lower {g : Bilinear} (h : Signature g) (w : Covec) : g (g.inverse w) = w := by
  obtain ⟨e,rfl⟩ := h.equiv
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply w

lemma upper_symm {q : Quads} (h : Signature (metric q)) (i j : Four) :
    upper i j q = upper j i q := by
  have he := metric_symm q ((metric q).inverse (coord i)) ((metric q).inverse (coord j))
  rw [h.lower,h.lower] at he
  exact he

lemma smooth_upper {q : Quads} (h : Signature (metric q)) (i j : Four) :
    ContDiffAt ℝ ∞ (upper i j) q := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (metric q) := by
    obtain ⟨e,he⟩ := h.equiv
    rw [he]
    exact contDiffAt_map_inverse e
  exact ((coord i).contDiff.contDiffAt).comp q
    ((hi.comp q smooth_metric.contDiffAt).clm_apply contDiffAt_const)

lemma upper_zero (i j : Four) : upper i j 0 = sign i * (if j = i then 1 else 0) := by
  unfold upper
  rw [metric_flat,show minkowski = minkowskiEquiv.toContinuousLinearMap from rfl,
    ContinuousLinearMap.inverse_equiv]
  change sign i * coord j (Vacuum.Geometry.axis i) = _
  simp

structure Good (q : Quads) : Prop where
  signature : Signature (metric q)
  timelike : upper 0 0 q < 0

lemma good_near : ∀ᶠ q in 𝓝 (0 : Quads), Good q := by
  have ht := (smooth_upper signature_near.self_of_nhds 0 0).continuousAt.eventually_lt
    continuousAt_const (show upper 0 0 0 < 0 by simp [upper_zero,sign])
  exact (signature_near.and ht).mono fun _ h => ⟨h.1,h.2⟩

end Einstein
end Vacuum.Repair
