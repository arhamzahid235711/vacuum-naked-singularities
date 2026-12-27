module

public import Vacuum.Exterior.TraceJets

/-!
Transport of angular bounds from the fixed closed disks
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Slice
open Forward.Travel Forward
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {l : Filter ι} {f : ι → Bool → Label → E} {n : ℕ} {m : ℝ}

theorem disk_image {y : Label} (h : 2 ≤ ‖y‖) : inversion y ∈ disk := by
  have h' := sup_r2 y
  have hp : 0 < r2 y := by nlinarith
  rw [disk,Metric.mem_closedBall,dist_zero_right,inversion,norm_smul,Real.norm_of_nonneg
    (show 0 ≤ 4 / r2 y by positivity),div_mul_eq_mul_div,(div_le_iff₀ hp)]
  nlinarith

def converted (P : Label → End E) (g : Bool → Label → E) : Prop :=
  ∀ j y, y ≠ 0 → g j y = P y (g (!j) (inversion y))

theorem smooth {P : Label → End E} {g : Bool → Label → E}
    (hP : ∀ y, y ≠ 0 → ContDiffAt ℝ n P y) (h : converted P g)
    (hg : ∀ j, cn n m (g j)) (j : Bool) : ContDiff ℝ n (g j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  rcases le_total ‖y‖ 2 with hy|hy
  · exact (hg j y (by simpa [disk] using hy)).1
  have hy' : y ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ((hP y hy').clm_apply
    (((hg (!j) _ (disk_image hy)).1).comp y (inversion_smooth hy' _))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy'] with z hz
  exact h j z hz

/-- Extend the measured bounds with constants independent of the
sheet and of the amplitude. In particular equality at radius two
does not require a slightly larger initial disk. -/
theorem cover {P : Label → End E}
    (hP : ∀ y, y ≠ 0 → ContDiffAt ℝ n P y)
    (hf : ∀ᶠ i in l, converted P (f i) ∧ ∀ j, cn n m (f i j))
    (j : Bool) : control l (fun i => f i j) n := by
  refine ⟨hf.mono (fun i hi => smooth hP hi.1 hi.2 j), fun K hk => ?_⟩
  let T := K ∩ {y : Label | 2 ≤ ‖y‖}
  have hc : IsCompact T := hk.inter_right (isClosed_le continuous_const continuous_norm)
  have he : ∀ x ∈ T, x ≠ 0 :=
    fun x hx => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.2)
  obtain ⟨B,hB,hb⟩ := Change.transfer_with n P hP hc he
    (show MapsTo inversion T disk from fun _ hx => disk_image hx.2)
  refine ⟨B*m,hf.mono ?_⟩
  intro i hi k hkn x hx
  have h' (a : Bool) : size n (f i a) disk m := fun r hr y hy => (hi.2 a y hy).2 r hr
  have hm : 0 ≤ m :=
    (norm_nonneg _).trans (h' j 0 (Nat.zero_le _) 0 (by simp [disk]))
  rcases le_total ‖x‖ 2 with hu|hu
  · exact (h' j k hkn x (by simpa [disk] using hu)).trans (le_mul_of_one_le_left hm hB)
  exact hb _ _ (smooth hP hi.1 hi.2 (!j)) (hi.1 j) m hm (h' _) _ hkn x ⟨hx,hu⟩

def vector (x : Label) := fderiv ℝ inversion (inversion x)

theorem vector_smooth {x : Label} (hx : x ≠ 0) (n : ℕ) : ContDiffAt ℝ n vector x :=
  ((inversion_smooth (inversion_ne hx) (↑n+1)).fderiv_right le_rfl).comp x
    (inversion_smooth hx _)

theorem vector_comp {y : Label} (hy : y ≠ 0) (v : Label) :
    vector y (fderiv ℝ inversion y v) = v := by
  have he : inversion ∘ inversion =ᶠ[𝓝 y] id :=
    (eventually_ne_nhds hy).mono fun _ h => twice h
  rw [vector,← ContinuousLinearMap.comp_apply,
    ← fderiv_comp y ((inversion_smooth (inversion_ne hy) 1).differentiableAt one_ne_zero)
      ((inversion_smooth hy 1).differentiableAt one_ne_zero),he.fderiv_eq,fderiv_id]
  rfl

theorem vector_law {A : Instability.Cut} (h : pull A A id) :
    converted vector (fun j => A.b (pole j)) := by
  intro j y hy
  cases j
  · change A.b south y = fderiv ℝ inversion (inversion y) (A.b north (inversion y))
    rw [(cut_laws h (inversion_ne hy)).2,twice hy]
  · change A.b north y = vector y (A.b south (inversion y))
    rw [← (cut_laws h hy).2,vector_comp hy]

theorem round_eq (x : Label) : Instability.round x = w x ^ 2 • (1 : Screen) := by
  rw [Instability.round,den_eq,w]

theorem round_smooth (m : WithTop ℕ∞) : ContDiff ℝ m Instability.round := by
  rw [funext round_eq]
  exact ((w_smooth m).pow 2).smul contDiff_const

theorem round_form (x v u : Label) :
    form (Instability.round x) v u = (w x)^2 * (v 0 * u 0 + v 1 * u 1) := by
  simp [form,round_eq,Fin.sum_univ_two]
  ring

theorem round_change : Change.pulls Instability.round Instability.round := by
  intro x hx
  have hd := (inversion_smooth hx 1).differentiableAt one_ne_zero
  have he : sky (-1) ∘ inversion =ᶠ[𝓝 x] sky 1 :=
    (eventually_ne_nhds hx).mono fun y hy => inverted_sky hy 1
  have hj := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((sky_smooth 1 _).differentiable one_ne_zero _) hd] at hj
  have hn (v : Label) : (w x)^2*r2 v = (w (inversion x))^2*r2 (fderiv ℝ inversion x v) := by
    rw [← norm_sky (s := 1) (by norm_num),← norm_sky (s := -1) (by norm_num),
      ← hj,ContinuousLinearMap.comp_apply]
  refine form_change hd fun v u => ?_
  rw [round_form,round_form]
  have h := hn (v+u)
  rw [map_add] at h
  simp only [r2,Pi.add_apply] at h
  have h₁ := hn v
  have h₂ := hn u
  unfold r2 at h₁ h₂
  linear_combination (h - h₁ - h₂)/2

theorem metric_law {A : Instability.Cut} (h : pull A A id) (r : ℝ) :
    converted Change.matrix (fun j y => A.g (pole j) y - r • Instability.round y) := by
  have hg : Change.pulls (A.g north) (A.g south) := fun _ hy => (cut_laws h hy).1
  intro j y hy
  have hj : Change.pulls (A.g (pole j)) (A.g (pole (!j))) := by
    cases j
    · exact hg.flip
    · exact hg
  dsimp only
  rw [hj _ hy,map_sub,map_smul,← round_change y hy]

end Slice
end Latitude
end Vacuum.Exterior
