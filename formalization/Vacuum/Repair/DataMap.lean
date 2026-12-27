module

public import Vacuum.Repair.StaticEstimates

/-!
# Uniform composition and derivative accounting for launch data
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] {r R e d C : ℝ} {m n : ℕ}
    {f : κ → State ι → ℝ} {U V : Field ι}

structure MapControl (m n : ℕ) (r C : ℝ) (A : Field ι → Field κ) : Prop where
  radius : 0 < r
  constant : 0 < C
  size : ∀ {R e}, 0 ≤ e → e ≤ r → ∀ {U}, SmallSlice m R e U → SmallSlice n R (C*e) (A U)
  gap : ∀ {R U V}, SmallSlice m R r U → SmallSlice m R r V →
    ∀ {x d}, 0 ≤ d → JetDifference m d U V x → JetDifference n (C*d) (A U) (A V) x

theorem SmoothMap.control (h : SmoothMap f) (m : ℕ) :
    ∃ r C, MapControl m m r C (applyState f) := by
  obtain ⟨r,hr,hf⟩ := h.radius
  obtain ⟨C,hC,hc⟩ := map_difference hr hf m
  refine ⟨r,C,hr,hC,?_,fun h k _ _ => hc _ _ _ h k _ _⟩
  intro R e he he' U hu
  have hu' := hu.weaken le_rfl he'
  refine ⟨h.support hr hf hu',fun i w hw x => ?_⟩
  have h₀ : SmallSlice m R r (0 : Field ι) :=
    ⟨⟨fun _ => contDiff_const,fun _ _ _ => rfl⟩,fun _ _ _ _ => by simp [hr.le]⟩
  have hc₀ : applyState f 0 = 0 := funext fun j => funext fun _ => h.zero j
  have hd : JetDifference m e U 0 x := by
    intro j v hv
    simpa using hu.2 j v hv x
  simpa only [hc₀,Pi.zero_apply,jet_zero,sub_zero] using hc R U 0 hu' h₀ x e he hd i w hw

omit [Fintype ι] [Fintype κ] in
theorem MapControl.comp {A : Field ι → Field κ} {B : Field κ → Field α}
    {s K : ℝ} {l : ℕ}
    (h : MapControl m n r C A) (k : MapControl n l s K B) :
    MapControl m l (min r (s/C)) (K*C) (B ∘ A) := by
  have hp : 0 < min r (s/C) := lt_min h.radius (div_pos k.radius h.constant)
  have h₁ : min r (s/C) ≤ r := min_le_left ..
  have h₂ {e} (he : e ≤ min r (s/C)) : C*e ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ h.constant).mp (he.trans (min_le_right ..))
  refine ⟨hp,mul_pos k.constant h.constant,?_,?_⟩
  · intro R e he he' U hu
    rw [mul_assoc]
    exact k.size (mul_nonneg h.constant.le he) (h₂ he') (h.size he (he'.trans h₁) hu)
  intro R U V hu hv x d hd hg
  rw [mul_assoc]
  exact k.gap ((h.size hp.le h₁ hu).weaken le_rfl (h₂ le_rfl))
    ((h.size hp.le h₁ hv).weaken le_rfl (h₂ le_rfl))
    (mul_nonneg h.constant.le hd)
    (h.gap (hu.weaken le_rfl h₁) (hv.weaken le_rfl h₁) hd hg)

def spatialLayer (U : Field ι) : Field (Layer ι) := fun i =>
  match i.1 with
  | none => U i.2
  | some k => diff k (U i.2)

omit [Fintype ι] in
lemma spatial_layer_control (m : ℕ) (hr : 0 < r) :
    MapControl (m+1) m r 1 (spatialLayer (ι:=ι)) := by
  refine ⟨hr,one_pos,?_,?_⟩
  · intro R e he he' U hu
    rw [one_mul]
    constructor
    · constructor
      · rintro ⟨_|k,i⟩
        · exact hu.1.smooth i
        exact jet_smooth (hu.1.smooth i) [k]
      rintro ⟨_|k,i⟩
      · exact hu.1.outside i
      exact (hu.1.outside i).jet [k]
    rintro ⟨_|k,i⟩ w hw x
    · exact hu.2 _ _ (hw.trans (Nat.le_succ _)) _
    have hh := hu.2 i (w++[k]) (by simpa) x
    rw [jet_append] at hh
    exact hh
  intro R U V hu hv x d hd hg
  rw [one_mul]
  rintro ⟨_|k,i⟩ w hw
  · exact hg i w (hw.trans (Nat.le_succ _))
  have hh := hg i (w++[k]) (by simpa)
  rw [jet_append,jet_append] at hh
  exact hh


end Wave
end Vacuum.Repair
