module

public import Vacuum.Global.MaximalGeodesic

/-!
# Propagation of nullness and time orientation

Metric compatibility preserves the quadratic norm. Backward uniqueness
at a zero velocity excludes an affine geodesic stopping in the interior.
The strict future sign can then be propagated on the entire interval.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- No nonzero null vector is orthogonal to a timelike vector. -/
theorem Lorentzian.null_pair_ne {g : Bilinear4} {T v : R4} (h : Lorentzian g)
    (hT : g T T < 0) (hv : g v v = 0) (hn : v ≠ 0) : g T v ≠ 0 := by
  obtain ⟨A,k,hk,ht,hA⟩ := h.adapt hT
  obtain ⟨x,rfl⟩ := A.surjective v
  intro he
  rw [← ht,hA,mink_time_left] at he
  have hx : x 0 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  rw [hA] at hv
  have hm := (mul_eq_zero.mp hv).resolve_left hk.ne'
  unfold mink at hm
  rw [hx] at hm
  have hxx : x = 0 := by
    ext i
    fin_cases i
    · exact hx
    all_goals
      change x _ = 0
      apply sq_eq_zero_iff.mp
      norm_num
      nlinarith only [hm,sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  exact hn (by rw [hxx,map_zero])

theorem constant_of_derivative_zero {S : Set ℝ} {f : ℝ → ℝ} (hs : IsPreconnected S)
    (hf : ∀ t ∈ S, HasDerivWithinAt f 0 S t) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  have he (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : f y = f x := by
    have hsub := hs.ordConnected.out hx hy
    have h₀ : ∀ t ∈ Icc x y, HasDerivWithinAt f 0 (Icc x y) t :=
      fun t ht => (hf t (hsub ht)).mono hsub
    have hle := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
      (f' := fun _ => 0) h₀ (fun _ _ => norm_zero.le) y (right_mem_Icc.mpr hxy)
    simpa [sub_eq_zero] using hle
  exact (le_total a b).elim (fun h => (he _ _ ha hb h).symm) (he _ _ hb ha)

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- Physical metric value on the tangent represented by p. -/
def square (p : P) : ℝ :=
  let i := Classical.choose (A.bundle_cover p)
  (A.data i).g (A.base i (A.π p)) (A.bundle i p).2 (A.bundle i p).2

variable {A} {p : P} {i : I} {S : Set ℝ} {f : ℝ → P}

theorem square_in (hp : p ∈ (A.bundle i).source) :
    A.square p = (A.data i).g (A.base i (A.π p)) (A.bundle i p).2 (A.bundle i p).2 := by
  let j := Classical.choose (A.bundle_cover p)
  have hj : p ∈ (A.bundle j).source := Classical.choose_spec (A.bundle_cover p)
  have hx := (A.source j p).mp hj
  have h := (A.change j i _ hx ((A.source i p).mp hp)).metric_at
    (A.bundle j p).2 (A.bundle j p).2
  rw [Function.comp_apply, (A.base j).left_inv hx, ← A.velocity j i p hj hp] at h
  exact h

theorem Geodesic.square_deriv (hf : A.Geodesic S f) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (A.square ∘ f) 0 S t := by
  obtain ⟨i,hi⟩ := A.bundle_cover (f t)
  have hx := (A.source i _).mp hi
  have hL := (A.regular i _ ((A.base i).map_source hx)).1
  let z := A.base i ∘ A.π ∘ f
  let v := fun u => (A.bundle i (f u)).2
  have hDg : DifferentiableAt ℝ (A.data i).g (z t) := hL.deriv
  have hg := hDg.hasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (E := Bilinear4) (f := z) (l := (A.data i).g) t (hf.position i t ht hi)
  have hv := hf.velocity i t ht hi
  have hd := (hg.clm_apply hv).clm_apply hv
  have hD : HasDerivWithinAt (fun u => (A.data i).g (z u) (v u) (v u)) 0 S t := by
    simp [z,Function.comp_def, CoordinateData.acceleration, hL.compat] at hd
    convert hd using 1
    abel
  apply hD.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [(hf.cont t ht).preimage_mem_nhdsWithin
    ((A.bundle i).open_source.mem_nhds hi)] with u hu
  exact square_in (p := f u) (i := i) hu

theorem Geodesic.square_constant (hf : A.Geodesic S f) (hs : IsPreconnected S)
    {s t : ℝ} (hs₀ : s ∈ S) (ht : t ∈ S) : A.square (f s) = A.square (f t) :=
  constant_of_derivative_zero hs (fun _ => hf.square_deriv) hs₀ ht

theorem Null.square_zero (hp : A.Null p) : A.square p = 0 := by
  obtain ⟨i,hi,hn⟩ := hp
  exact (square_in hi).trans hn.1

/-- A zero initial tangent gives the stationary geodesic. -/
theorem constant_geodesic (hp : p ∈ (A.bundle i).source) (hv : (A.bundle i p).2 = 0) :
    A.Geodesic S (fun _ => p) := by
  have hz (j : I) (hj : p ∈ (A.bundle j).source) : (A.bundle j p).2 = 0 := by
    rw [A.velocity i j p hp hj, hv, map_zero]
  refine ⟨continuousOn_const, ?_, ?_⟩
  · intro j t _ hj
    change p ∈ (A.bundle j).source at hj
    rw [hz j hj]
    exact (hasDerivAt_const t (A.base j (A.π p))).hasDerivWithinAt
  intro j t _ hj
  change p ∈ (A.bundle j).source at hj
  rw [hz j hj, CoordinateData.acceleration, map_zero, neg_zero]
  exact (hasDerivAt_const t (0 : R4)).hasDerivWithinAt

theorem Geodesic.velocity_ne_zero [T2Space P] (hf : A.Geodesic S f) (hs : IsPreconnected S)
    {s t : ℝ} (hs₀ : s ∈ S) (hn : A.Null (f s)) (ht : t ∈ S)
    (hi : f t ∈ (A.bundle i).source) : (A.bundle i (f t)).2 ≠ 0 := by
  intro hz
  have he : f s = f t := hf.unique_on (constant_geodesic hi hz) hs ht rfl hs₀
  rw [he] at hn
  exact (A.null_iff hi |>.mp hn).ne_zero hz

/-- The strict future direction is preserved, even across arbitrarily
many coordinate changes. -/
theorem Geodesic.preserves_null [T2Space P] (hf : A.Geodesic S f) (hs : IsPreconnected S)
    {s t : ℝ} (hs₀ : s ∈ S) (hn : A.Null (f s)) (ht : t ∈ S) : A.Null (f t) := by
  have hzero (u : ℝ) (hu : u ∈ S) (j : I) (hj : f u ∈ (A.bundle j).source) :
      (A.data j).g (A.base j (A.π (f u))) (A.bundle j (f u)).2 (A.bundle j (f u)).2 = 0 :=
    (square_in hj).symm.trans ((hf.square_constant hs hu hs₀).trans hn.square_zero)
  refine (interval_iff hs (P := fun u => A.Null (f u)) ?_ hs₀ ht).mp hn
  intro u hu
  obtain ⟨j,hj⟩ := A.bundle_cover (f u)
  let z := A.base j ∘ A.π ∘ f
  let v := fun y => (A.bundle j (f y)).2
  let τ (y : ℝ) := (A.data j).g (z y) ((A.data j).T (z y)) (v y)
  have hL := (A.regular j _ ((A.base j).map_source ((A.source j _).mp hj))).1
  have hne : τ u ≠ 0 := hL.signature.null_pair_ne hL.orient (hzero u hu j hj)
    (hf.velocity_ne_zero hs hs₀ hn hu hj)
  have hx : Tendsto z (𝓝[S] u) (𝓝 (z u)) := (hf.position j u hu hj).continuousWithinAt
  have hv : ContinuousWithinAt v S u := (hf.velocity j u hu hj).continuousWithinAt
  have hg : ContinuousWithinAt ((A.data j).g ∘ z) S u := hL.metric.tendsto.comp hx
  have hT : ContinuousWithinAt ((A.data j).T ∘ z) S u := hL.time.tendsto.comp hx
  have hc : Tendsto τ (𝓝[S] u) (𝓝 (τ u)) :=
    (hg.clm_apply hT).clm_apply hv
  have hsign : ∀ᶠ y in 𝓝[S] u, τ u < 0 ↔ τ y < 0 := by
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · exact (hc.eventually (eventually_lt_nhds hneg)).mono fun _ hy => iff_of_true hneg hy
    exact (hc.eventually (eventually_gt_nhds hpos)).mono fun _ hy =>
      iff_of_false hpos.not_gt hy.not_gt
  have hiff (y : ℝ) (hy : y ∈ S) (hyj : f y ∈ (A.bundle j).source) :
      A.Null (f y) ↔ τ y < 0 := (A.null_iff hyj).trans
    ⟨fun h => h.2, fun hh => ⟨hzero y hy j hyj,hh⟩⟩
  filter_upwards [hsign, eventually_mem_nhdsWithin, (hf.cont u hu).preimage_mem_nhdsWithin
    ((A.bundle j).open_source.mem_nhds hj)] with y hy hy' hyj
  exact (hiff u hu hj).trans (hy.trans (hiff y hy' hyj).symm)

end PhysicalAtlas
end Vacuum.Global
