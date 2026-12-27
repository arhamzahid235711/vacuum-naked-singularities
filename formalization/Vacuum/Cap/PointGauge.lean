module

public import Vacuum.Cap.TrackNorm

/-!
Pointwise gauge identities on open sets. The temporal range is
imposed only when restricting back to the normalized slab. This
keeps the derivative hypotheses two-sided at v=1 and v=2.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

structure PointGauge (M : Lorentz) (E : Tetrad) (x : Vec) : Prop where
  null : NullAt M E x
  incoming : E 0 x = axis 0
  dual : ∀ a, M.g x (E 0 x) a = -2*a 1
  parallel : ParallelN M E x

variable {M : ℕ → Lorentz} {L : Lorentz} {E : ℕ → Tetrad} {A : Tetrad}
    {k n : ℕ} {y : ℕ → Vec} {x : Vec}

theorem normalized_point (h : NormalizedAt L A x) : PointGauge L A x :=
  ⟨h.near.self_of_nhds,h.incoming,h.dual.self_of_nhds,h.parallel.self_of_nhds⟩

theorem null_of_gram (hx : x ∈ L.domain)
    (hg : ∀ i j, L.g x (A i x) (A j x) = normalGram i j) : NullAt L A x := by
  have hu : L.gram x (screenVectors A x) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hg 2 2
    · exact hg 2 3
    · exact hg 3 2
    · exact hg 3 3
  have h₀ : L.g x (A 0 x) (A 1 x) = -2 := hg 0 1
  have hz : A 0 x ≠ 0 := by
    intro he
    rw [he,map_zero] at h₀
    norm_num at h₀
  refine ⟨⟨hx,hz,hg 0 0,?_,by rw [hu,Matrix.det_one]; exact one_ne_zero⟩,
    ⟨h₀,hg 1 1,?_⟩,hu⟩
  · intro i
    fin_cases i
    · exact hg 2 0
    exact hg 3 0
  intro i
  fin_cases i
  · exact hg 2 1
  exact hg 3 1

theorem MovingFrame.null (h : MovingFrame M L E A k y x)
    (hr : ∀ᶠ j in atTop, NullAt (M j) (E j) (y j)) : NullAt L A x := by
  apply null_of_gram h.inside
  intro i l
  have ht := eval_limit (eval_limit h.metric.values (h.frame i).values) (h.frame l).values
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (hr.mono fun _ hj => (hj.gram i l).symm))

theorem MovingFrame.gauge (h : MovingFrame M L E A k y x)
    (hr : ∀ᶠ j in atTop, PointGauge (M j) (E j) (y j)) : PointGauge L A x := by
  refine ⟨h.null (hr.mono fun _ hj => hj.null),?_,?_,?_⟩
  · exact tendsto_nhds_unique (h.frame 0).values (tendsto_const_nhds.congr'
      (hr.mono fun _ hj => hj.incoming.symm))
  · intro a
    have ht := eval_limit (eval_limit h.metric.values (h.frame 0).values)
      (tendsto_const_nhds (x:=a))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (hr.mono fun _ hj => (hj.dual a).symm))
  intro i
  have ht := ((h.metric.reduce (Nat.le_succ (k+1))).cov h.inside (h.lower 0) (h.frame i)).values
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (hr.mono fun _ hj => (hj.parallel i).symm))

theorem gauge_normalized (hg : ∀ᶠ z in 𝓝 x, PointGauge L A z)
    (hr : ∀ i, ContDiffAt ℝ 2 (A i) x)
    (hv : 1 ≤ x 1) (hw : x 0/x 1 ≤ 1/3) (ha : |x 0/x 1| ≤ 1) :
    NormalizedAt L A x :=
  ⟨⟨⟨hg.mono fun _ hz => hz.null,
    fun i => (hr i).differentiableAt (by norm_num)⟩,hr⟩,
    hg.self_of_nhds.incoming,hg.mono fun _ hz => hz.dual,
    hg.mono fun _ hz => hz.parallel,hv,hw,ha⟩

theorem MovingFrame.classical (h : MovingFrame M L E A k y x)
    (hg : ∀ᶠ z in 𝓝 x, PointGauge L A z) (hv : L.IsVacuum)
    (ha : Annular x) (hk : n+1 ≤ k) : ClassicalAt L A n x := by
  have ht (i : Slot) := (h.frame i).target
  have hr (i : Slot) : ContDiffAt ℝ 2 (A i) x :=
    (ht i).of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))
  exact ⟨gauge_normalized hg hr ha.scale.1 ha.band.upper ha.band.magnitude,
    ha,hv,h.metric.target.of_le (Nat.cast_le.mpr (by omega)),
    fun i => (ht i).of_le (Nat.cast_le.mpr (by omega)),hg.mono fun _ hz => hz.incoming⟩

theorem MovingFrame.geometry_small (h : MovingFrame M L E A k y x)
    (ha : Annular x) (hk : n ≤ k) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ᶠ p in atTop, geometrySum n (M p) (E p) (y p) ≤ ε^2) :
    GeometrySmall n L A x ε :=
  ⟨ha,he,le_of_tendsto (h.geometry ha.inside ha.off hk) hs⟩

end Vacuum.Cap
