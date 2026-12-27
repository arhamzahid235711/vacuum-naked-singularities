module

public import Vacuum.Flow.Static
public import Vacuum.Flow.Order
public import Vacuum.Flow.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

/-!
# Forward angular flow on finite and unbounded time intervals

The axial field in a pole chart need not be bounded. On each finite
interval the constant curve and the global Lipschitz bound provide
a tube with an explicit radius. The subsequent tensor equation is
linear along this curve and has a different Lipschitz constant.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Evolves (f : ℝ → E → E) (u : ℝ → E) :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (f t (u t)) (Ici 0) t

theorem Evolves.segment {f : ℝ → E → E} {u : ℝ → E} (hu : Evolves f u) (T : ℝ) :
    Solves f 0 T u :=
  fun t ht => (hu t ht.1).mono Icc_subset_Ici_self

theorem Evolves.interior {f : ℝ → E → E} {u : ℝ → E} (hu : Evolves f u)
    {t : ℝ} (ht : 0 < t) : HasDerivAt u (f t (u t)) t :=
  (hu t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem glue {f : ℝ → E → E} {e : E}
    (hl : ∀ T : ℝ, 0 ≤ T → ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (f t))
    (hs : ∀ T : ℝ, 0 ≤ T → ∃ u : ℝ → E, u 0 = e ∧ Solves f 0 T u) :
    ∃ u, u 0 = e ∧ Evolves f u := by
  choose! U hU hV using hs
  let u := fun t => U t t
  have he (T : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) : u t = U T t := by
    obtain ⟨K,hK⟩ := hl t ht.1
    have h0 := ht.1.trans ht.2
    have hu : Solves f 0 t (U T) := fun s hs =>
      (hV T h0 s (Icc_subset_Icc le_rfl ht.2 hs)).mono (Icc_subset_Icc le_rfl ht.2)
    exact (hV t ht.1).unique hu (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun s hs => (hK s hs).lipschitzOnWith) ((hU t ht.1).trans (hU T h0).symm)
      (show t ∈ Icc 0 t from ⟨ht.1,le_rfl⟩)
  refine ⟨u,hU _ le_rfl,?_⟩
  intro t ht
  let T := t+1
  have hl : t < T := lt_add_one t
  have ha : t ∈ Icc 0 T := ⟨ht,hl.le⟩
  have hw : Icc (0:ℝ) T ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T,Iio_mem_nhds hl, fun _ hy => ⟨hy.2,hy.1.le⟩⟩
  rw [he T t ha]
  exact ((hV T (ht.trans hl.le) t ha).congr (he T) (he T t ha)).mono_of_mem_nhdsWithin hw

theorem angular [FiniteDimensional ℝ E] {b : E → E} {K : ℝ≥0}
    (hb : LipschitzWith K b) (x : E) :
    ∃ u, u 0 = x ∧ Evolves (fun _ => b) u := by
  let _ := FiniteDimensional.completeSpace ℝ E
  apply glue (fun _ _ => ⟨K,fun _ _ => hb⟩)
  intro T hT
  let d := ‖b x‖
  let r := factor (K*2:ℝ≥0) (T-0) * d + 1
  have hr : 0 < r :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (factor_pos (K*2).coe_nonneg (sub_nonneg.mpr hT)).le (norm_nonneg _))
      zero_lt_one
  have hu : Solves (fun _ _ => 0) 0 T (fun _ => x) :=
    fun t _ => (hasDerivAt_const t x).hasDerivWithinAt
  obtain ⟨L,hL⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    hb.continuous.continuousOn
  obtain ⟨u,hi,hs,_⟩ := continue_in_tube (S := closedBall x r) (g := fun _ => b)
    (ε := d) (K := K) (L := L.toNNReal) (y := x) hT hr hu (fun _ _ => Subset.rfl)
    (hb.continuous.comp continuous_snd).continuousOn
    (fun _ _ y hy => (hL y hy).trans (Real.le_coe_toNNReal L))
    (fun _ _ => hb.lipschitzOnWith) (norm_nonneg _) (le_add_of_nonneg_right zero_le_one)
    (by simp [d]) (by intros; simp [d])
  exact ⟨u,hi,hs⟩


theorem linear [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (ha : ContinuousOn A (Ici 0))
    (e : E) : ∃ u, u 0 = e ∧ Evolves (fun t => A t) u := by
  apply glue
  · intro T _
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ha.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
    exact ⟨K.toNNReal,fun t ht => (A t).lipschitzWith.weaken
      (NNReal.coe_le_coe.mp ((hK t ht).trans (Real.le_coe_toNNReal _)))⟩
  · intro T hT
    obtain ⟨u,hi,hu⟩ := Flow.linear hT (ha.mono Icc_subset_Ici_self) e
    exact ⟨u,hi,fun t ht => (hu t ht).hasDerivWithinAt⟩

variable {f : E → E} {u v : ℝ → E}

theorem Evolves.autonomous {K : ℝ≥0} {S : Set E} (hu : Evolves (fun _ => f) u)
    (hv : Evolves (fun _ => f) v) (hl : LipschitzOnWith K f S)
    {t : ℝ} (ht : 0 ≤ t) (hi : u 0 = v 0)
    (ha : MapsTo u (Icc 0 t) S) (hb : MapsTo v (Icc 0 t) S) : u t = v t :=
  (hu.segment t).unique (hv.segment t) ha hb (fun _ _ => hl) hi ⟨ht,le_rfl⟩

theorem Evolves.add (hu : Evolves (fun _ => f) u) {s : ℝ} (hs : 0 ≤ s) :
    Evolves (fun _ => f) (fun t => u (s + t)) := by
  intro t ht
  have hm : MapsTo (fun t => s + t) (Ici 0) (Ici 0) := fun _ hx => add_nonneg hs hx
  have hd : HasDerivAt (fun x => s + x) 1 t := (hasDerivAt_id' t).const_add _
  simpa only [one_smul,Function.comp_def] using!
    (hu (s+t) (add_nonneg hs ht)).scomp t hd.hasDerivWithinAt hm


theorem Evolves.unique [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f)
    (hu : Evolves (fun _ => f) u) (hv : Evolves (fun _ => f) v) (hi : u 0 = v 0)
    {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.segment t).cont
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.segment t).cont
  let S := closedBall (0:E) (max K L)
  obtain ⟨J,hJ⟩ := (hf.contDiffOn (s := S)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ..) (isCompact_closedBall ..)
  refine hu.autonomous hv hJ ht hi (fun x hx => ?_) (fun x hx => ?_)
  · simpa only [S,mem_closedBall,dist_zero_right] using (hK x hx).trans (le_max_left K L)
  · simpa only [S,mem_closedBall,dist_zero_right] using (hL x hx).trans (le_max_right K L)

variable [FiniteDimensional ℝ E] {X : Type} [NormedAddCommGroup X]
  {p : X → E} {w : ℝ → X → E} {T : ℝ}

theorem local_bunch (hf : ContDiff ℝ 1 f)
    (hi : ∀ x, w 0 x = p x) (hd : ∀ x, Evolves (fun _ => f) (fun t => w t x))
    (hT : 0 ≤ T) (x : X) (hp : ContinuousAt p x) :
    ∃ r > (0:ℝ), ∃ L : ℝ, Bunch 0 T (closedBall x r) (closedBall (0:E) L)
      (fun _ => f) p w := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let u := fun t => w t x
  have hu : Solves (fun _ => f) 0 T u := (hd x).segment T
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.cont
  let S := closedBall (0:E) (K+1)
  have hs := isCompact_closedBall (0:E) (K+1)
  obtain ⟨J,hJ⟩ := (hf.contDiffOn (s := S)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ..) hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf.continuous.continuousOn
  let D := factor (J*2:ℝ≥0) (T-0)
  have hD : 0 < D := factor_pos (J*2).coe_nonneg (sub_nonneg.mpr hT)
  obtain ⟨r,hr,hR⟩ := nhds_basis_closedBall.mem_iff.mp
    (hp.preimage_mem_nhds (closedBall_mem_nhds (p x) (inv_pos.mpr hD)))
  have room : ∀ t ∈ Icc 0 T, closedBall (u t) 1 ⊆ S := by
    intro t ht y hy
    rw [mem_closedBall,add_comm]
    refine (dist_triangle y (u t) 0).trans (add_le_add hy ?_)
    rw [dist_zero_right]
    exact hK t ht
  refine ⟨r,hr,K+1,fun z _ => hi z,fun z _ => (hd z).segment T,?_⟩
  rintro ⟨s,z⟩ ⟨ht,hz⟩
  have hx : dist (u 0) (p z) ≤ D⁻¹ := by
    rw [show u 0 = p x from hi _,dist_comm]
    exact hR hz
  obtain ⟨v,hv,h₁,h₂,_⟩ := continue_in_tube (S := S) (g := fun _ => f)
    (ε := D⁻¹) (K := J) (L := C.toNNReal) hT zero_lt_one hu room
    (hf.continuous.comp continuous_snd).continuousOn
    (fun _ _ y hy => (hC y hy).trans (Real.le_coe_toNNReal _)) (fun _ _ => hJ)
    (inv_pos.mpr hD).le (mul_inv_cancel₀ hD.ne').le hx (by intros; simp [hD.le])
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hd z).segment T).cont
  let U := closedBall (0:E) (max (K+1) B)
  obtain ⟨L,hL⟩ := (hf.contDiffOn (s := U)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ..) (isCompact_closedBall ..)
  have hz' : v s = w s z :=
    h₁.unique ((hd z).segment T)
      (h₂.mono_right (closedBall_subset_closedBall (le_max_left _ _)))
      (fun t h => by
        rw [mem_closedBall,dist_zero_right]
        exact (hB _ h).trans (le_max_right _ _)) (fun _ _ => hL)
      (hv.trans (hi z).symm) ht
  change w s z ∈ S
  rw [← hz']
  exact h₂ ht

end Forward
end Vacuum.Exterior
