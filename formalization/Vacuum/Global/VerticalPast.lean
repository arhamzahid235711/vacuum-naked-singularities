module

public import Vacuum.Global.CylinderClock
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positive historical levels on the cylinder

For a continuous scalar w restrict each vertical interval to the part
before its first fall below c. The resulting sets are compact without
any assumption on monotonicity beyond the physical region. The positive
domain is a union of such levels. The construction avoids unrelated
positive components after a zero of the conformal factor.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder

variable {W : Type*} {K : Set W} {w : ℝ × W → ℝ}
    {c : ℝ} {z : ℝ × W}

def column (z : ℝ × W) (a : ℝ) : ℝ × W := (a*z.1,z.2)

theorem column_cont [TopologicalSpace W] : Continuous (fun p : ℝ × (ℝ × W) => column p.2 p.1) :=
  (continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd

/-- A vertical history including its two endpoints. -/
def Above (w : ℝ × W → ℝ) (c : ℝ) (z : ℝ × W) : Prop :=
  ∀ t ∈ Icc 0 z.1, c ≤ w (t,z.2)

def Positive (w : ℝ × W → ℝ) (z : ℝ × W) : Prop :=
  ∀ t ∈ Icc 0 z.1, 0 < w (t,z.2)

/-- A compact portion of the vertical past, restricted to the model
cylinder. The base K is closed and may have an edge. -/
def level (K : Set W) (w : ℝ × W → ℝ) (c : ℝ) : Set (ℝ × W) :=
  {z | z ∈ full K ∧ Above w c z}

theorem along {t : ℝ} (hz : z ∈ full K) (ht : t ∈ Icc 0 z.1) :
    (t,z.2) ∈ full K := ⟨⟨ht.1,ht.2.trans hz.1.2⟩,hz.2⟩

theorem above_iff (hz : 0 ≤ z.1) :
    Above w c z ↔ ∀ a ∈ Icc (0:ℝ) 1, c ≤ w (column z a) := by
  constructor
  · intro h a ha
    exact h _ ⟨mul_nonneg ha.1 hz,mul_le_of_le_one_left hz ha.2⟩
  intro h t ht
  rcases hz.eq_or_lt with he|hp
  · have ht0 : t = 0 := le_antisymm (ht.2.trans_eq he.symm) ht.1
    simpa [column,ht0] using h 0 (left_mem_Icc.mpr zero_le_one)
  have hh := h (t/z.1) ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩
  simpa only [column,div_mul_cancel₀ t hp.ne'] using hh

theorem level_compact [TopologicalSpace W] (hK : IsCompact K) (hw : Continuous w) : IsCompact (level K w c) := by
  have he : level K w c = full K ∩
      ⋂ a ∈ Icc (0:ℝ) 1, {z : ℝ × W | c ≤ w (column z a)} := by
    ext z
    simp only [level,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact and_congr_right fun h => above_iff h.1.1
  rw [he]
  refine (isCompact_Icc.prod hK).inter_right (isClosed_biInter fun a _ => ?_)
  have hv : Continuous (fun z : ℝ × W => column z a) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  exact isClosed_le continuous_const (hw.comp hv)

theorem level_down {t : ℝ} (hz : z ∈ level K w c) (ht : t ∈ Icc 0 z.1) :
    (t,z.2) ∈ level K w c :=
  ⟨along hz.1 ht,fun s hs => hz.2 s ⟨hs.1,hs.2.trans ht.2⟩⟩

theorem level_value (hz : z ∈ level K w c) : c ≤ w z :=
  hz.2 z.1 (right_mem_Icc.mpr hz.1.1.1)

theorem positive_iff [TopologicalSpace W] (hw : Continuous w) :
    Positive w z ↔ ∃ c, 0 < c ∧ Above w c z := by
  constructor
  · intro h
    have hcont : Continuous (fun t : ℝ => w (t,z.2)) :=
      hw.comp (continuous_id.prodMk continuous_const)
    exact isCompact_Icc.exists_forall_le' hcont.continuousOn h
  rintro ⟨c,hc,h⟩ t ht
  exact hc.trans_le (h _ ht)

theorem positive_down {t : ℝ} (hz : Positive w z) (ht : t ∈ Icc 0 z.1) :
    Positive w (t,z.2) := fun s hs => hz s ⟨hs.1,hs.2.trans ht.2⟩

end Vacuum.Global.Cylinder
