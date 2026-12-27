module

public import Vacuum.Repair.LocalizedEmbedding

/-!
# Lipschitz dependence in lower mixed norms on strict subdomains of dependence
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r c T R b τ : ℝ}

theorem local_stability (L : Law ι r) (m : ℕ)
    (hc : 0 ≤ c) (hs : L.transmission c) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b+c*τ < R) (hT : τ < T) :
    ∃ C > (0:ℝ), ∀ p U V, Solves L T p R U → Solves L T p R V →
      (∀ z ∈ cyl T p R, Level (m+3) r U z) →
      (∀ z ∈ cyl T p R, Level (m+3) r V z) →
      ∀ e ≥ 0, (∀ y, ‖y-p‖ < R → Gap (m+2) e U V (0,y)) →
      ∀ z : Event, |z.1| ≤ τ → ‖z.2-p‖ ≤ b → MixedGap m (C*e) U V z := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show b < R-c*τ by linarith)
  have ha₀ := (hb.trans ha.le)
  have haR : a < R := by linarith [mul_nonneg hc hτ]
  let s := (a-b)/2
  have hs₀ : 0 < s := half_pos (sub_pos.mpr ha)
  obtain ⟨K,hK,hk⟩ := local_energy_stability (R:=R) L (m+2) hc hs ha₀ (by linarith) hT
  obtain ⟨B,hB,hg⟩ := mixed_gap L m
  let D := lipCost s * Real.sqrt K
  have hD : 0 ≤ D := mul_nonneg (lipCost_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨B*(1+D),by positivity,fun p U V u v hu hv e he hi z ht hx => ?_⟩
  have hz : z ∈ cyl T p R := ⟨ht.trans_lt hT,hx.trans_lt (ha.trans haR)⟩
  have hh := hk p U V u v hu hv e hi z.1 ht
  have hd : Gap m (D*e) U V z := by
    intro i w hw
    have hx' : ‖z.2-p‖ + 5/4*s ≤ a := by unfold s; linarith
    exact spatial_from_energy
      (fun _ hy => (u.regular i).at_ball (ht.trans_lt hT) haR hy)
      (fun _ hy => (v.regular i).at_ball (ht.trans_lt hT) haR hy)
      he hK (hh i) hs₀ hx' w hw
  rw [mul_assoc]
  exact hg T p R U V u v
    (fun z hz => (hu z hz).mono (by omega) le_rfl)
    (fun z hz => (hv z hz).mono (by omega) le_rfl) z hz _ (by positivity)
    (hd.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he))

theorem robust_launch (L : Law ι r) (m : ℕ) (hm : 2 ≤ m)
    (hc : 0 ≤ c) (hs : L.transmission c) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hR : b+c*τ < R/2) (hT : τ < T) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ V : Field ι → ℝ → Field ι,
      (∀ e ≥ 0, e ≤ δ → ∀ U : Field ι, SmallSlice (m+5) R e U →
        V U 0 = U ∧ Solves L T 0 (R/2) (liftColumn (V U)) ∧
        ∀ z ∈ cyl T 0 (R/2), Mixed (m+3) (C*e) (liftColumn (V U)) z) ∧
      (∀ U W : Field ι, SmallSlice (m+5) R δ U → SmallSlice (m+5) R δ W →
        ∀ d ≥ 0, (∀ x, ‖x‖ < R/2 → ∀ i (w : Word),
          w.length ≤ m+2 → |jet w (U i) x - jet w (W i) x| ≤ d) →
        ∀ z : Event, |z.1| ≤ τ → ‖z.2‖ ≤ b →
          MixedGap m (C*d) (liftColumn (V U)) (liftColumn (V W)) z) := by
  have hR₀ : 0 < R := by linarith [mul_nonneg hc hτ]
  obtain ⟨δ,hδ,A,hA,ha⟩ := smooth_launch L (m:=m+3) (by omega) hR₀ (hτ.trans_lt hT)
  obtain ⟨D,hD,hd⟩ := local_stability L m hc hs hb hτ hR hT
  let cost (U : Field ι) := sInf {e : ℝ | 0 ≤ e ∧ SmallSlice (m+5) R e U}
  have hh (U : Field ι) {e : ℝ} (he : 0 ≤ e) (hu : SmallSlice (m+5) R e U) :
      0 ≤ cost U ∧ cost U ≤ e ∧ SmallSlice (m+5) R (cost U) U := by
    let E := {e : ℝ | 0 ≤ e ∧ SmallSlice (m+5) R e U}
    have hE : E.Nonempty := ⟨e,he,hu⟩
    have hb : ∀ a ∈ E, 0 ≤ a := fun _ h => h.1
    refine ⟨le_csInf hE hb,csInf_le (show BddBelow E from ⟨0,hb⟩)
      (show e ∈ E from ⟨he,hu⟩),hu.1,fun i w hw x => ?_⟩
    exact le_csInf hE (fun e he => he.2.2 i w hw x)
  classical
  choose! V hv using fun U hu => ha (cost U) (hh U hδ.le hu).1
    (hh U hδ.le hu).2.1 U (hh U hδ.le hu).2.2
  refine ⟨δ,hδ,A+D,by positivity,V,?_,?_⟩
  · intro e he he' U hu
    have hu' : SmallSlice (m+5) R δ U :=
      ⟨hu.1,fun i w hw x => (hu.2 i w hw x).trans he'⟩
    obtain ⟨hi,hu₁,hu₂⟩ := hv U hu'
    refine ⟨hi,hu₁,fun z hz i w hw => ?_⟩
    exact ((hu₂ z hz).2.2 i w hw).trans (mul_le_mul
      (le_add_of_nonneg_right hD.le) (hh U he hu).2.1 (hh U he hu).1 (by positivity))
  intro U W hu hw d he hi z ht hx i w hl
  obtain ⟨hiu,hu₁,hu₂⟩ := hv U hu
  obtain ⟨hiw,hw₁,hw₂⟩ := hv W hw
  have hgap (y : Space) (hy : ‖y-0‖ < R/2) :
      Gap (m+2) d (liftColumn (V U)) (liftColumn (V W)) (0,y) := by
    intro j w hj
    change |jet w (V U 0 j) y - jet w (V W 0 j) y| ≤ d
    rw [hiu,hiw]
    exact hi y (by simpa using hy) j w hj
  exact (hd 0 _ _ hu₁ hw₁ (fun z hz => (hu₂ z hz).1) (fun z hz => (hw₂ z hz).1)
    d he hgap z ht (by simpa using hx) i w hl).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) he)


end Wave
end Vacuum.Repair
