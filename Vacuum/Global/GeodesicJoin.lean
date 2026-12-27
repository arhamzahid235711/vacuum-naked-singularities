module

public import Vacuum.Global.GeodesicUnique

/-!
# Splicing geodesics at a terminal event

The matching condition is equality in phase space. It includes velocity,
so both one-sided derivatives agree at the seam.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem deriv_union_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ} {S T : Set ℝ} {f : ℝ → E} {v : E} (hs : IsClosed S) (ht : IsClosed T)
    (hx : x ∈ S ∪ T) (h₁ : x ∈ S → HasDerivWithinAt f v S x)
    (h₂ : x ∈ T → HasDerivWithinAt f v T x) :
    HasDerivWithinAt f v (S ∪ T) x := by
  by_cases hxs : x ∈ S
  · by_cases hxt : x ∈ T
    · exact (h₁ hxs).union (h₂ hxt)
    apply (h₁ hxs).mono_of_mem_nhdsWithin
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ht.isOpen_compl.mem_nhds hxt)] with y hy hn
    exact hy.resolve_right hn
  apply (h₂ (hx.resolve_left hxs)).mono_of_mem_nhdsWithin
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hxs)] with y hy hn
  exact hy.resolve_left hn

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I} {f g : ℝ → P} {S T : Set ℝ} {a b c : ℝ} {p : P}

theorem Geodesic.union_closed (hf : A.Geodesic S f) (hg : A.Geodesic T f)
    (hs : IsClosed S) (ht : IsClosed T) : A.Geodesic (S ∪ T) f :=
  ⟨hf.cont.union_of_isClosed hg.cont hs ht,
    fun i t hx hi => deriv_union_closed hs ht hx
      (fun hh => hf.position i t hh hi) (fun hh => hg.position i t hh hi),
    fun i t hx hi => deriv_union_closed hs ht hx
      (fun hh => hf.velocity i t hh hi) (fun hh => hg.velocity i t hh hi)⟩

theorem Geodesic.congr (hf : A.Geodesic S f) (he : EqOn g f S) : A.Geodesic S g := by
  refine ⟨hf.cont.congr he, ?_, ?_⟩
  · intro i t ht hi
    rw [he ht] at hi ⊢
    exact (hf.position i t ht hi).congr (fun u hu => by simp [he hu]) (by simp [he ht])
  intro i t ht hi
  rw [he ht] at hi ⊢
  exact (hf.velocity i t ht hi).congr (fun u hu => by simp [he hu]) (by simp [he ht])

theorem Geodesic.translate (hf : A.Geodesic S f) (h : MapsTo (fun u => u - a) T S) :
    A.Geodesic T (fun u => f (u-a)) := by
  let shift (u : ℝ) := u-a
  have hc : ContinuousOn shift T := (continuous_id.sub continuous_const).continuousOn
  have hd (u : ℝ) : HasDerivWithinAt shift 1 T u :=
    ((hasDerivAt_id' u).sub_const a).hasDerivWithinAt
  refine ⟨hf.cont.comp hc h, ?_, ?_⟩
  · intro i t ht hi
    have hpos := (hf.position i _ (h ht) hi).scomp t (hd t) h
    rw [one_smul] at hpos
    exact hpos
  intro i t ht hi
  have hvel := (hf.velocity i _ (h ht) hi).scomp t (hd t) h
  rw [one_smul] at hvel
  exact hvel

theorem Geodesic.splice (hf : A.Geodesic (Icc 0 a) f) (hg : A.Geodesic (Icc 0 b) g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : f a = g 0) :
    ∃ k, A.Geodesic (Icc 0 (a+b)) k ∧ EqOn k f (Icc 0 a) ∧
      EqOn k (fun t => g (t-a)) (Icc a (a+b)) := by
  let k : ℝ → P := fun t => if t ≤ a then f t else g (t-a)
  have hk₁ : EqOn k f (Icc 0 a) := fun t ht => ite_eq_left ht.2
  have hk₂ : EqOn k (fun t => g (t-a)) (Icc a (a+b)) := by
    intro t ht
    rcases ht.1.eq_or_lt with heq|hlt
    · subst t
      simp [k, he]
    exact ite_eq_right hlt.not_ge
  have hg' := hg.translate (a := a) (T := Icc a (a+b)) (by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2]⟩)
  refine ⟨k, ?_, hk₁, hk₂⟩
  rw [← Icc_union_Icc_eq_Icc ha (le_add_of_nonneg_right hb)]
  exact (hf.congr hk₁).union_closed (hg'.congr hk₂) isClosed_Icc isClosed_Icc

theorem Geodesic.extend (hf : A.Geodesic (Icc 0 a) f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : A.Admits (f a) b) : A.Admits (f 0) (a+b) := by
  obtain ⟨g,h₀,hg⟩ := h
  obtain ⟨k,hk,he,_⟩ := hf.splice hg ha hb h₀.symm
  exact ⟨k,he (left_mem_Icc.mpr ha),hk⟩

theorem Admits.shorter (h : A.Admits p b) (hle : a ≤ b) : A.Admits p a := by
  obtain ⟨f,h₀,hf⟩ := h
  exact ⟨f,h₀,hf.restrict (Icc_subset_Icc_right hle)⟩

theorem Admits.longer (h : A.Admits p a) (ha : 0 ≤ a) : ∃ c > a, A.Admits p c := by
  obtain ⟨f,h₀,hf⟩ := h
  obtain ⟨δ,hδ,hd⟩ := A.positive_time (f a)
  exact ⟨a+δ,lt_add_of_pos_right a hδ,h₀ ▸ hf.extend ha hδ.le hd⟩

end PhysicalAtlas
end Vacuum.Global
