module

public import Vacuum.Cap.SelectedPair

/-!
# Matching by equality of the regular negative-side metric and tetrad

The neighborhoods on the two sides of this comparison are permitted
to depend on the front point and on the two limits. There is no
equality assumption for any member of either approximating sequence.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

def Behind (L R : Lorentz) (A B : Tetrad) :=
  ∀ x ∈ Base.center, x 0 = 0 → ∀ᶠ z in 𝓝 x, z 0 < 0 →
    L.g z = R.g z ∧ ∀ i, A i z = B i z

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad} {a b d : ℝ} {n : ℕ} {x : Vec} {σ : ℕ → ℕ}

theorem Realized.local_eq (h : Realized M E k U L A) (hx : x ∈ U) (hr : x ∈ R.domain)
    (hg : L.g =ᶠ[𝓝 x] R.g) (hf : ∀ i, A i =ᶠ[𝓝 x] B i) (t : U1) :
    t.value L A x = t.value R B x := by
  have hh := h.point hx
  have ht : MovingFrame M R E B k (fun _ => x) x :=
    ⟨hh.near,hr,hh.metric.congr (Eventually.of_forall fun _ => EventuallyEq.rfl) hg,
      fun i => (hh.frame i).congr (Eventually.of_forall fun _ => EventuallyEq.rfl) (hf i)⟩
  exact tendsto_nhds_unique (hh.observed t).values (ht.observed t).values

def Reaches (U : Set Vec) := ∀ x ∈ Base.center, x 0 = 0 → ∀ᶠ z in 𝓝 x, z 0 < 0 → z ∈ U

theorem reaches_negative (ha : a < 0) (hb : 0 < b) : Reaches (regularBand a b) := by
  intro z hz hu
  have ht : z ∈ interior (wide a b) := covered
    ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    (by rw [hu,zero_div]; exact ⟨ha,hb⟩)
  filter_upwards [isOpen_interior.eventually_mem ht] with y hy hn
  exact ⟨hy,hn.ne⟩

theorem Behind.matched (h : Behind L R A B) (p : Scope M E k U L A) (q : Scope N F l V R B)
    (hp : Reaches U) (hq : Reaches V) (hf : Facing M E k) (hg : Facing N F l) :
    Matched M E N F := by
  intro z hz hu t
  let γ : ℝ → Vec := fun u => z + u • axis 0
  have hγ : Tendsto γ (𝓝[<] (0:ℝ)) (𝓝 z) := by
    have hc : Continuous γ := by unfold γ; fun_prop
    simpa [γ] using (hc.continuousAt (x:=0)).continuousWithinAt (s:=Iio 0) |>.tendsto
  have he : ∀ᶠ u in 𝓝[<] (0:ℝ),
      traceJet M E t [] (γ u) = traceJet N F t [] (γ u) := by
    filter_upwards [hγ.eventually (hp z hz hu),hγ.eventually (hq z hz hu),
      hγ.eventually (eventually_eventually_nhds.mpr (h z hz hu)),self_mem_nhdsWithin]
      with u h₁ h₂ h₃ h₄
    have hh : γ u 0 < 0 := by simpa [γ,hu] using h₄
    have ht := (continuous_apply (A:=fun _ : Slot => ℝ) 0).continuousAt.eventually
      (isOpen_Iio.eventually_mem hh)
    have hv := (h₃.and ht).mono fun _ hy => hy.1 hy.2
    rw [p.realized.value (h₁ hh),q.realized.value (h₂ hh)]
    exact p.realized.local_eq (h₁ hh) (q.realized.domain.symm ▸ h₂ hh)
      (hv.mono fun _ hy => hy.1) (fun i => hv.mono fun _ hy => hy.2 i) t
  have hj (j : Bool) : profileAt (observable M E t j) [] z =
      profileAt (observable N F t j) [] z := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((hf.center z hz hu t j).continuous (admits_nil ..)).tendsto.comp hγ)
      (((hg.center z hz hu t j).continuous (admits_nil ..)).tendsto.comp hγ) ?_
    filter_upwards [he] with u hh
    have hr := congrArg (part j) hh
    cases j <;> exact hr
  exact Complex.ext (hj false) (hj true)

end Vacuum.Cap
