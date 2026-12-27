module

public import Vacuum.Global.NullEntrance
public import Vacuum.Global.SlabSequence

/-!
# Physical normal length and the marked end

A normal ray is a genuine phase curve of the physical atlas on a
positive interval with the normalized collar germ at zero. The affine
length is a supremum over actual realizations of such curves. No interior
flow is required on the initial cone itself.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal
namespace Vacuum.Global.PhysicalAtlas

variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I} {f g : ℝ → P}

theorem Geodesic.of_local {S : Set ℝ}
    (h : ∀ t ∈ S, ∃ U, t ∈ U ∧ U ∈ 𝓝[S] t ∧ A.Geodesic U f) : A.Geodesic S f := by
  constructor
  · intro t ht
    obtain ⟨_,h₁,h₂,h₃⟩ := h _ ht
    exact (h₃.cont t h₁).mono_of_mem_nhdsWithin h₂
  · intro i t ht hi
    obtain ⟨_,h₁,h₂,h₃⟩ := h _ ht
    exact (h₃.position i t h₁ hi).mono_of_mem_nhdsWithin h₂
  intro i t ht hi
  obtain ⟨_,h₁,h₂,h₃⟩ := h _ ht
  exact (h₃.velocity i t h₁ hi).mono_of_mem_nhdsWithin h₂

theorem Geodesic.join_positive {a : ℝ} (ha : 0 < a)
    (hf : A.Geodesic (Ioc 0 a) f) (hg : A.Geodesic (Ici 0) g) (he : f a = g 0) :
    ∃ k, A.Geodesic (Ioi 0) k ∧ EqOn k f (Ioc 0 a) := by
  let k (t : ℝ) := if t ≤ a then f t else g (t-a)
  have h₁ : EqOn k f (Ioc 0 a) := fun t ht => ite_eq_left ht.2
  have h₂ : EqOn k (fun t => g (t-a)) (Ici a) := by
    intro t ht
    rcases (show a ≤ t from ht).eq_or_lt with h|h
    · subst t
      simp [k,he]
    exact ite_eq_right h.not_ge
  have hk := (hg.translate (a := a) (T := Ici a) (fun t ht => sub_nonneg.mpr ht)).congr h₂
  refine ⟨k, .of_local ?_, h₁⟩
  intro t ht
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (show 0 < t from ht) ha)
  have hbt := (lt_min_iff.mp hb').1
  have hba := (lt_min_iff.mp hb').2
  have hsub : Icc b a ⊆ Ioc 0 a := fun _ hu => ⟨hb.trans_le hu.1,hu.2⟩
  have hjoin := ((hf.congr h₁).restrict hsub).union_closed hk isClosed_Icc isClosed_Ici
  rw [Icc_union_Ici_eq_Ici hba.le] at hjoin
  exact ⟨Ici b,hbt.le,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hbt),hjoin⟩

namespace CutPoint
variable {p : A.CutPoint} {a b : ℝ} {α β : ℝ → R4 × R4}

/-- Germ uniqueness is used only after prescribing the actual initial
phase, and is valid even if the physical chart omits the cut point. -/
theorem Arc.unique_germ (ha : p.Arc a α) (hb : p.Arc b β) :
    α =ᶠ[𝓝[>] 0] β := by
  obtain ⟨K,V,hV,hL⟩ := (CoordinateData.spray_regular (p.regular _ p.mem).2
    p.screen.normal).exists_lipschitzOnWith
  have hw {d : ℝ} {γ : ℝ → R4 × R4} (h : p.Arc d γ) :
      ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ u ∈ uIcc 0 t, u ∈ Icc 0 d ∧ γ u ∈ V := by
    have hne := (h.phase 0 (left_mem_Icc.mpr h.pos.le)).continuousWithinAt
    have hv : V ∈ 𝓝 (γ 0) := h.initial.symm ▸ hV
    exact near_spans isPreconnected_Ici self_mem_Ici
      (Filter.Eventually.and (Icc_mem_nhdsGE h.pos : ∀ᶠ u in 𝓝[≥] (0 : ℝ), u ∈ Icc 0 d)
        ((hne.tendsto.eventually hv).filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsGE h.pos))))
      |>.mono fun _ hh u hu => (hh u hu).2
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  filter_upwards [(hw ha).filter_mono hle,(hw hb).filter_mono hle,
    eventually_mem_nhdsWithin] with t hα hβ ht
  have ht' : 0 ≤ t := le_of_lt ht
  rw [uIcc_of_le ht'] at hα hβ
  apply (ode_endpoints (f := α) (g := β) hL ht' ?_ ?_).mp (ha.initial.trans hb.initial.symm)
  · exact fun t ht => ⟨(hα t ht).2,
      (ha.phase _ (hα t ht).1).mono (fun u hu => (hα u hu).1)⟩
  exact fun t ht => ⟨(hβ t ht).2,
    (hb.phase _ (hβ t ht).1).mono (fun u hu => (hβ u hu).1)⟩

variable (p)

def Starts (f : ℝ → P) : Prop :=
  ∃ a α, p.Arc a α ∧ EqOn f (p.lift α) (Ioc 0 a)

def Reaches (b : ℝ) : Prop :=
  0 < b ∧ ∃ f, p.Starts f ∧ A.Geodesic (Ioc 0 b) f

/-- Maximal inward physical length in exactly the scale paired to −2
with the chosen outgoing generator. -/
def length : ℝ≥0∞ := ⨆ b : ℝ, ⨆ _ : p.Reaches b, ENNReal.ofReal b

variable {p}

theorem Starts.unique_germ (hf : p.Starts f) (hg : p.Starts g) :
    f =ᶠ[𝓝[>] 0] g := by
  obtain ⟨_,_,ha,hea⟩ := hf
  obtain ⟨_,_,hb,heb⟩ := hg
  filter_upwards [ha.unique_germ hb,Ioc_mem_nhdsGT ha.pos,Ioc_mem_nhdsGT hb.pos] with t he h₁ h₂
  rw [hea h₁,heb h₂,lift,lift,Function.comp_apply,Function.comp_apply,he]

theorem Starts.unique_on [T2Space P] (hf : p.Starts f) (hg : p.Starts g)
    {S : Set ℝ} (hs : IsPreconnected S) (h₀ : S ∈ 𝓝[>] (0 : ℝ))
    (hf' : A.Geodesic S f) (hg' : A.Geodesic S g) : EqOn f g S := by
  obtain ⟨t,ht,he⟩ := (Filter.Eventually.and h₀ (hf.unique_germ hg)).exists
  exact hf'.unique_on hg' hs ht he

theorem Reaches.le_length (h : p.Reaches b) : ENNReal.ofReal b ≤ p.length :=
  le_iSup_of_le b (le_iSup_of_le h le_rfl)

theorem length_le {c : ℝ} (h : ∀ b, p.Reaches b → b ≤ c) :
    p.length ≤ ENNReal.ofReal c :=
  iSup_le fun b => iSup_le fun hb => ENNReal.ofReal_le_ofReal (h b hb)

theorem full_ray (p : A.CutPoint) (h : A.NC) :
    ∃ f, p.Starts f ∧ A.Geodesic (Ioi 0) f := by
  obtain ⟨a,α,ha,hn⟩ := p.exists_arc
  have he := right_mem_Ioc.mpr ha.pos
  obtain ⟨g,h₀,hg⟩ := h _ (ha.physical_null he (hn _ he))
  obtain ⟨k,hk,hk₀⟩ := ha.geodesic.join_positive ha.pos hg h₀.symm
  exact ⟨k,⟨a,α,ha,hk₀⟩,hk⟩

theorem length_infinite (p : A.CutPoint) (h : A.NC) : p.length = ∞ := by
  obtain ⟨f,hf,hg⟩ := p.full_ray h
  by_contra hn
  let b := p.length.toReal + 1
  have hb : p.Reaches b :=
    ⟨by unfold b; positivity,f,hf,hg.restrict Ioc_subset_Ioi_self⟩
  have he := (ENNReal.ofReal_le_iff_le_toReal hn).mp hb.le_length
  exact (lt_add_of_pos_right _ one_pos).not_ge he

end CutPoint

/-- Positive-cut families with pointwise collar and scale data. No
uniformity in the choice of charts or the existence time is required. -/
abbrev CutFamily (A : PhysicalAtlas X P I) (Dir : Type*) :=
  ∀ s : ℝ, 0 < s → Dir → A.CutPoint

variable {Dir : Type*} (C : CutFamily A Dir)

/-- Only positive values are used in the end criterion. -/
def normalLengths : EndLength Dir :=
  fun s ξ => if hs : 0 < s then (C s hs ξ).length else 0

theorem normalLengths_pos {s : ℝ} (hs : 0 < s) (ξ : Dir) :
    normalLengths C s ξ = (C s hs ξ).length := dite_eq_left hs

theorem NC.all_normals_infinite (h : A.NC) : AllNormalsInfinite (normalLengths C) := by
  intro s hs ξ
  rw [normalLengths_pos C hs]
  exact (C s hs ξ).length_infinite h

theorem NC.complete_end (h : A.NC) : CompleteEnd (normalLengths C) :=
  (h.all_normals_infinite C).complete

theorem SlabSequence.complete_end [T2Space P] (R : SlabSequence A) :
    CompleteEnd (normalLengths C) :=
  R.nc.complete_end C

end Vacuum.Global.PhysicalAtlas
