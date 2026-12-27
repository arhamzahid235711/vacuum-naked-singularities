module

public import Vacuum.Flow.Classical
public import Vacuum.Band.Patch

/-!
# Continuous jets as regular factors in the optical band
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


open Band
variable {K : Set X} {S : Set Y} {T : Set (ℝ × X)} {σ r A : ℝ}
    {f : ℝ × X → E} {F : ι → ℝ × X → E}
    {u : ℝ × X → ℝ × Y} {U : ι → ℝ × X → ℝ × Y}
    {g : ℝ × Y → V} {G : ι → ℝ × Y → V}

theorem regular_factor (hv : Convex ℝ K) (hr : r ∈ Icc (0:ℝ) 1)
    (hp : 0 < σ) (hs : σ ≤ 1) (ha : 0 ≤ A)
    (hd : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 f z)
    (hb : ∀ z ∈ cylinder K, ‖fderiv ℝ f z‖ ≤ A) :
    PowerBound K A 0 σ (fun _ => r) f := by
  refine ⟨hv,ha,le_rfl,hp,hs,by simp,
    fun z hz => (hd z hz).continuousAt.continuousWithinAt,
    fun z hz _ => (hd z hz).differentiableAt (by simp),?_⟩
  intro z hz hn
  have hw : dist z.1 r ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2,hr.1,hr.2]
  exact (hb z hz).trans (le_mul_of_one_le_right ha
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.mpr hn) hw (sub_nonpos.mpr hs)))


theorem Data.patch [FiniteDimensional ℝ X] (hd : Data l T 2 F f) (ht : IsCompact T)
    (hk : IsCompact K) (hv : Convex ℝ K) (hi : cylinder K ⊆ interior T)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : 0 < σ) (hs : σ ≤ 1) :
    Patch l K 0 σ (fun _ _ => r) (fun _ => r) F f := by
  have hx := hi.trans interior_subset
  have hj := hd.derivative ht
  have hh := hj.derivative ht
  have hm : (∀ z ∈ cylinder K, ContDiffAt ℝ 2 f z) ∧
      ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ 2 (F i) z := by
    obtain ⟨hf,hF⟩ := hd.classical ht
    simp only [Nat.cast_ofNat] at hf hF
    exact ⟨fun _ hz => hf _ (hi hz),hF.mono fun _ hu _ hz => hu _ (hi hz)⟩
  obtain ⟨R,hR,hb,hB⟩ := hj.bound ht
  have hc : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 f z :=
    fun z hz => (hm.1 _ hz).of_le (by norm_num)
  refine ⟨hc,R,fun _ _ => hr,Eventually.of_forall fun _ _ _ => hr,
    fun _ hz => (hc _ hz).differentiableAt (by simp),?_,?_,hk,
    regular_factor hv hr hp hs hR.le (fun _ hz => (hm.1 _ hz).fderiv_right (by norm_num))
      (fun _ hz => hb _ (hx hz)),?_,?_,?_,?_,?_⟩
  · exact hm.2.mono fun _ hu _ hz => (hu _ hz).of_le (by norm_num)
  · exact fun _ _ => hd.values.2.2.mono (fun _ hz => hx hz.1)
  · filter_upwards [hm.2,hB] with i hu hw
    exact regular_factor hv hr hp hs hR.le (fun _ hz => (hu _ hz).fderiv_right (by norm_num))
      (fun _ hz => hw _ (hx hz))
  · exact hm.2.mono fun _ hu _ hz => (hu _ hz).fderiv_right (by norm_num)
  · exact tendstoUniformlyOn_iff.mpr (fun _ he => Eventually.of_forall fun _ _ _ => by simpa)
  · exact fun _ _ => hj.values.2.2.mono (fun _ hz => hx hz.1)
  · exact fun _ _ => hh.values.2.2.mono (fun _ hz => hx hz.1)

end Vacuum.Flow
