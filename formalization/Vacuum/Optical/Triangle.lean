module

public import Vacuum.Optical.Distance
import Mathlib.Tactic.LinearCombination

/-!
# The triangle inequality at the scale-invariant exponent

We integrate a two-term inequality on the entire half-ray and only then
take the angular supremum. No bounded affine interval is inserted.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry
variable {D : Type*} {q r v : D → Ray}

theorem jet_bound [TopologicalSpace D] [CompactSpace D] (a : Family q) (b : Family r)
    {E : Type*} [NormedAddCommGroup E] {f : CutJet → E} (hf : Continuous f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ, ∀ u ∈ Icc (0:ℝ) 1,
      ‖f ((q ξ).jet u) - f ((r ξ).jet u)‖ ≤ K := by
  obtain ⟨K,hK⟩ := (cyl_compact D).exists_bound_of_continuousOn
    ((hf.comp_continuousOn a.continuous).sub (hf.comp_continuousOn b.continuous))
  exact ⟨|K|,abs_nonneg _,fun ξ u hu =>
    (hK (ξ,u) (mem_cyl ξ hu)).trans (le_abs_self K)⟩

theorem Family.finite [TopologicalSpace D] [CompactSpace D] (a : Family q) (b : Family r) :
    Finite q r := by
  obtain ⟨A,_,ha⟩ := jet_bound a b (show Continuous (fun p : CutJet => p.2.2.1) from
    continuous_snd.snd.fst)
  obtain ⟨B,_,hb⟩ := jet_bound a b CutJet.metric_cont
  obtain ⟨C,_,hc⟩ := jet_bound a b CutJet.speed_cont
  obtain ⟨H,hH,hh⟩ := jet_bound a b CutJet.shear_cont
  have hi (ξ : D) : IntegrableOn ((q ξ).energy (r ξ)) (Ioi 0) ∧ shearError q r ξ ≤ H := by
    obtain ⟨hj,_,hk⟩ := Ray.energy_bound (a.regular ξ) (b.regular ξ)
      (((a.shear_cont ξ).sub (b.shear_cont ξ)).norm) (A := H) (by
        intro u hu
        rw [(a.regular ξ).shear_jet hu,(b.regular ξ).shear_jet hu]
        exact hh ξ u (Ioo_subset_Icc_self hu))
    exact ⟨hj,Real.sqrt_le_iff.mpr ⟨hH,hk⟩⟩
  refine ⟨⟨A,forall_mem_range.mpr ?_⟩,⟨B,forall_mem_range.mpr ?_⟩,
    ⟨C,forall_mem_range.mpr ?_⟩,⟨H,forall_mem_range.mpr (fun ξ => (hi ξ).2)⟩,
    fun ξ => (hi ξ).1⟩
  · intro p
    rw [discrepancy,((a.regular p.1).physical p.2.property).1,
      ((b.regular p.1).physical p.2.property).1]
    exact ha p.1 _ (compact_nonneg p.2.property)
  · intro p
    rw [metricError,((a.regular p.1).physical p.2.property).2.1,
      ((b.regular p.1).physical p.2.property).2.1]
    exact hb p.1 _ (compact_nonneg p.2.property)
  · intro p
    rw [speedError,((a.regular p.1).physical p.2.property).2.2,
      ((b.regular p.1).physical p.2.property).2.2,← Real.norm_eq_abs]
    exact hc p.1 _ (compact_nonneg p.2.property)


theorem young {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    (a+b)^2 ≤ (x+y)*(a^2/x+b^2/y) := by
  field_simp
  nlinarith only [sq_nonneg (a*y-b*x)]

theorem split_energy (q r v : Ray) {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) :
    q.energy v s ≤ (x+y)*(q.energy r s / x + r.energy v s / y) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (cutShear q.G s) (cutShear r.G s) (cutShear v.G s)
  unfold Ray.energy
  apply (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (young hx hy _ _)) hs).trans
  exact le_of_eq (by ring)

theorem en_nonneg (a b : Ray) : 0 ≤ ∫ s in Ioi 0, a.energy b s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (le_of_lt hs) (sq_nonneg _)

theorem div_bound {a x : ℝ} (hx : 0 < x) (ha : Real.sqrt a ≤ x) : a/x ≤ x :=
  (div_le_iff₀ hx).mpr (by rw [← sq]; exact (Real.sqrt_le_iff.mp ha).2)

theorem shear_tri_aux (u : Finite q r) (w : Finite r v) (z : Finite q v) (ξ : D)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : shearError q r ξ ≤ x) (hb : shearError r v ξ ≤ y) :
    shearError q v ξ ≤ x + y := by
  have hi := (u.integral ξ).div_const x
  have hj := (w.integral ξ).div_const y
  have h : IntegrableOn (fun s => (q ξ).energy (r ξ) s / x + (r ξ).energy (v ξ) s / y)
      (Ioi 0) := hi.add hj
  have hh := integral_mono_ae (z.integral ξ) (h.const_mul (x+y)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
      split_energy _ _ _ hx hy (le_of_lt hs))
  rw [integral_const_mul,integral_add hi hj,integral_div,integral_div] at hh
  refine Real.sqrt_le_iff.mpr ⟨by positivity,hh.trans ?_⟩
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold shearError at ha hb
  exact add_le_add (div_bound hx ha) (div_bound hy hb)

theorem shear_tri (u : Finite q r) (w : Finite r v) (z : Finite q v) (ξ : D) :
    shearError q v ξ ≤ shearError q r ξ + shearError r v ξ := by
  apply le_of_forall_pos_le_add
  intro e he
  have ha : 0 ≤ shearError q r ξ := Real.sqrt_nonneg _
  have hb : 0 ≤ shearError r v ξ := Real.sqrt_nonneg _
  have hd := shear_tri_aux u w z ξ (x := shearError q r ξ + e/2)
    (y := shearError r v ξ + e/2) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith


theorem sup_triangle {I : Type*} [Nonempty I] {f g h : I → ℝ}
    (hf : BddAbove (range f)) (hg : BddAbove (range g))
    (hh : ∀ x, h x ≤ f x + g x) : (⨆ x, h x) ≤ (⨆ x, f x) + (⨆ x, g x) :=
  ciSup_le fun x => (hh x).trans (add_le_add (le_ciSup hf x) (le_ciSup hg x))

theorem distance_triangle [Nonempty D] (u : Finite q r) (w : Finite r v) (z : Finite q v) :
    distance q v ≤ distance q r + distance r v := by
  have hc := sup_triangle (h := discrepancy q v) u.cut w.cut
    (fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have hm := sup_triangle (h := metricError q v) u.metric w.metric
    (fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have hv := sup_triangle (h := speedError q v) u.velocity w.velocity
    (fun p => by
      simp only [speedError,← Real.dist_eq]
      exact dist_triangle _ _ _)
  have hs := sup_triangle (h := shearError q v) u.shear w.shear (shear_tri u w z)
  apply (add_le_add (add_le_add (add_le_add hc hm) hv) hs).trans
  unfold distance
  exact le_of_eq (by ring)

theorem distance_symm (q r : D → Ray) : distance q r = distance r q := by
  have hq : discrepancy q r = discrepancy r q := funext fun _ => norm_sub_rev _ _
  have hr : metricError q r = metricError r q := funext fun _ => norm_sub_rev _ _
  have hc : speedError q r = speedError r q := funext fun _ => abs_sub_comm _ _
  have hs : shearError q r = shearError r q := by
    ext ξ
    unfold shearError Ray.energy
    simp_rw [norm_sub_rev (cutShear (q ξ).G _)]
  rw [distance,distance,hq,hr,hc,hs]

end Vacuum.Optical
