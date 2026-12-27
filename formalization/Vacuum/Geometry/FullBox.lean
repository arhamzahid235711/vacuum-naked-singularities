module

public import Vacuum.Geometry.FrameDensity
public import Vacuum.Geometry.FrontInverse
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Almost everywhere control in physical volume gives pointwise control
on each closed box for all continuous quantities. The box is assumed
to have strictly positive width in every coordinate. In particular
the angular bound and the compact chart extend to the signed front,
where the a priori mixed hypotheses were not pointwise assumptions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter MeasureTheory Shell

variable {K : Set Vec} {n : ℕ} {M : Lorentz} {E : Tetrad} {a b x : Vec}
    {D ε B : ℝ}

theorem closure_box (h : ∀ i, a i < b i) : closure (interior (Icc a b)) = Icc a b := by
  rw [← pi_univ_Icc,interior_pi_set (finite_univ),closure_pi_set]
  exact pi_congr rfl (fun i _ => closure_interior_Icc (h i).ne)

namespace SmoothBox

variable (s : SmoothBox M E n a b)
include s

theorem ae_simple : volume.restrict (Icc a b) ≪ M.volumeOn (Icc a b) := by
  apply withDensity_absolutelyContinuous' (M.volumeMeasurable measurableSet_Icc s.domain)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact (ENNReal.ofReal_pos.mpr (M.volume_pos (s.domain hy))).ne'

theorem subset_of_ae (h : ∀ i, a i < b i) (hc : IsClosed K)
    (ht : ∀ᵐ x ∂M.volumeOn (Icc a b), x ∈ K) : Icc a b ⊆ K := by
  have hv := s.ae_simple.ae_le ht
  have he : volume (interior (Icc a b) ∩ Kᶜ) = 0 := by
    apply measure_mono_null (inter_subset_inter_left _ interior_subset)
    simpa only [ae_iff,mem_compl_iff,inter_comm,Measure.restrict_apply hc.measurableSet.compl]
      using (show volume.restrict (Icc a b) Kᶜ = 0 from hv)
  rw [← closure_box h]
  apply closure_minimal _ hc
  intro y hy
  by_contra hn
  exact (isOpen_interior.inter hc.isOpen_compl).measure_ne_zero volume ⟨y,hy,hn⟩ he

theorem le_of_ae {f g : Vec → ℝ} (h : ∀ i, a i < b i)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ∀ᵐ x ∂M.volumeOn (Icc a b), f x ≤ g x) (hx : x ∈ Icc a b) : f x ≤ g x := by
  have ht : (fun x => max (f x) (g x)) =ᵐ[volume.restrict (Icc a b)] g :=
    (show ∀ᵐ x ∂volume.restrict (Icc a b), f x ≤ g x from s.ae_simple.ae_le he).mono
      fun _ hy => max_eq_right hy
  have hu := Measure.eqOn_of_ae_eq ht (hf.sup hg) hg (closure_box h).symm.subset hx
  exact (le_max_left _ _).trans_eq hu

theorem global_charts (h : ∀ i, a i < b i) (hc : IsCompact K)
    (hs : ShellNorms n M E (M.volumeOn (Icc a b)) K D ε) (hb : 2 ≤ B)
    (hr : ∀ x ∈ K, |speed x| ≤ B/2-1) :
    Icc a b ⊆ K ∧ ∀ x ∈ Icc a b, AngularBound E x B := by
  refine ⟨s.subset_of_ae h hc.isClosed hs.region,?_⟩
  obtain ⟨G,F,_,_,ha⟩ := hs.mixed
  intro x hx i hi j hj
  have ht (y : Vec) (hy : y ∈ Icc a b) :
      ContinuousAt (fun z => |z 1 * E i z j|) y :=
    ((continuous_apply 1).continuousAt.mul
      (continuousAt_pi.mp (((s.reserve hy).diff i).continuousAt) j)).abs
  apply s.le_of_ae h (fun y hy => (ht y hy).continuousWithinAt) continuousOn_const _ hx
  filter_upwards [ha,hs.region] with y hy hm
  exact (hy.geometry hs.nonneg hs.small hb (hr y hm)).2.2.2.1 i hi j hj

end SmoothBox
end Vacuum.Geometry.Spin.Spherical.Calc
