module

public import Vacuum.Global.CausalClosed

/-!
# Continuous causal paths in an ordered spacetime

Realization of the relation by continuous ordered paths, and the
past endpoint property for continuous ordered curves, are the two
path inputs. Arbitrary pauses are permitted. The result assembles
a single continuous past curve from countably many pieces.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {M : Ambient X I} (R : M.DiamondOrder)

def Ordered (σ : ℝ → X) (S : Set ℝ) : Prop :=
  ContinuousOn σ S ∧ ∀ s ∈ S, ∀ t ∈ S, s ≤ t → R.rel (σ s) (σ t)

def Realized : Prop :=
  ∀ x y, R.rel x y → ∃ σ, R.Ordered σ (Icc (-1:ℝ) 0) ∧ σ 0 = y ∧ σ (-1) = x

def Ends (a : X → B) (m : Set B) : Prop :=
  ∀ γ, R.Ordered γ (Iic 0) → (¬ ∃ p, Tendsto γ atBot (𝓝 p)) →
    ∃ b ∈ m, Tendsto (a ∘ γ) atBot (𝓝 b)

variable {R} {a : X → B} {m : Set B}

theorem Ends.timelike (hp : R.Ends a m) : M.PastEndpoints a m := by
  intro γ hγ he
  apply hp γ ⟨hγ.1,?_⟩ he
  intro s _ t ht hst
  apply order_past_pieces (R := R.rel) (fun p => R.contains (.refl p))
    (fun _ _ _ => R.trans) _ hst ht
  intro n u v hu huv hv
  obtain ⟨σ,hs,hσ⟩ := hγ.2 n
  rw [hσ u ⟨hu,huv.trans hv⟩,hσ v ⟨hu.trans huv,hv⟩]
  exact R.contains (hs.link hu huv hv)

theorem Realized.between (H : R.Realized) {x y : X} (h : R.rel x y) :
    ∃ S : Set X, IsPreconnected S ∧ x ∈ S ∧ y ∈ S ∧ ∀ z ∈ S, R.rel x z ∧ R.rel z y := by
  obtain ⟨σ,hs,rfl,rfl⟩ := H x y h
  have hx : (-1:ℝ) ∈ Icc (-1:ℝ) 0 := ⟨le_rfl,by norm_num⟩
  have hy : (0:ℝ) ∈ Icc (-1:ℝ) 0 := ⟨by norm_num,le_rfl⟩
  refine ⟨σ '' Icc (-1:ℝ) 0,isPreconnected_Icc.image _ hs.1,mem_image_of_mem _ hx,
    mem_image_of_mem _ hy,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨hs.2 _ hx _ ht ht.1,hs.2 _ ht _ hy ht.2⟩

theorem Realized.concatenation (H : R.Realized) {p : ℕ → X}
    (hp : ∀ n, R.rel (p (n+1)) (p n)) :
    ∃ γ, R.Ordered γ (Iic 0) ∧ ∀ n : ℕ, γ (-n) = p n := by
  choose σ hs h₀ h₁ using fun n => H _ _ (hp n)
  let γ : ℝ → X := fun t => σ ⌊-t⌋₊ (t + ⌊-t⌋₊)
  have hg (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(n:ℝ)-1) (-n)) :
      γ t = σ n (t+n) := by
    rcases ht.1.eq_or_lt with he | hl
    · have he' : t = -((n+1 : ℕ) : ℝ) := by push_cast; linarith
      have ht' : t+n = -1 := by linarith
      rw [ht',h₁]
      unfold γ
      rw [he',neg_neg,Nat.floor_natCast,neg_add_cancel]
      exact h₀ _
    · have ht₀ : 0 ≤ -t := by linarith only [ht.2,Nat.cast_nonneg (α := ℝ) n]
      have he : ⌊-t⌋₊ = n := (Nat.floor_eq_iff ht₀).mpr
        ⟨by linarith only [ht.2], by linarith only [hl]⟩
      simp only [γ,he]
  have hc (n : ℕ) : ContinuousOn γ (Icc (-(n:ℝ)-1) (-n)) := by
    apply ((hs n).1.comp (f := fun t : ℝ => t+n)
      (continuous_id.add continuous_const).continuousOn ?_).congr (fun t ht => hg n t ht)
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hfin (n : ℕ) : ContinuousOn γ (Icc (-(n:ℝ)) 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hboth := (hc n).union_of_isClosed ih isClosed_Icc isClosed_Icc
      rw [Icc_union_Icc_eq_Icc (by linarith) (by simp)] at hboth
      simpa [neg_add,sub_eq_add_neg,add_comm] using hboth
  refine ⟨γ,⟨?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt (-t)
    have hlow : -(n:ℝ) < t := by linarith
    apply ((hfin n) t ⟨hlow.le,ht⟩).mono_of_mem_nhdsWithin
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_gt_nhds hlow).filter_mono nhdsWithin_le_nhds] with s hs' h'
    exact ⟨h'.le,hs'⟩
  · intro s _ t ht hst
    apply order_past_pieces (R := R.rel) (fun p => R.contains (.refl p))
      (fun _ _ _ => R.trans) _ hst ht
    intro n u v hu huv hv
    have ha (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 0) : γ (w-n) = σ n w := by
      rw [hg n (w-n) ⟨by linarith [hw.1],by linarith [hw.2]⟩,sub_add_cancel]
    rw [ha u ⟨hu,huv.trans hv⟩,ha v ⟨hu.trans huv,hv⟩]
    exact (hs n).2 _ ⟨hu,huv.trans hv⟩ _ ⟨hu.trans huv,hv⟩ huv
  intro n
  simp only [γ,neg_neg,Nat.floor_natCast,neg_add_cancel,h₀]

theorem Ends.chain (hp : R.Ends a m) (H : R.Realized) {p : ℕ → X}
    (h : ∀ n, R.rel (p (n+1)) (p n)) (hne : ¬ ∃ x, Tendsto p atTop (𝓝 x)) :
    ∃ b ∈ m, Tendsto (a ∘ p) atTop (𝓝 b) := by
  obtain ⟨γ,hγ,he⟩ := H.concatenation h
  have ht : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hno : ¬ ∃ x, Tendsto γ atBot (𝓝 x) := by
    rintro ⟨x,hx⟩
    exact hne ⟨x,(hx.comp ht).congr' (Eventually.of_forall he)⟩
  obtain ⟨b,hb,hlim⟩ := hp γ hγ hno
  exact ⟨b,hb,(hlim.comp ht).congr' (Eventually.of_forall fun n => congrArg a (he n))⟩

end Vacuum.Global.Ambient.DiamondOrder
