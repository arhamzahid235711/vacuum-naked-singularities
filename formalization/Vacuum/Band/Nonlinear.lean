module

public import Vacuum.Band.GraphLimit
public import Vacuum.Geometry.MetricLimit

/-!
# Nonlinear functions of the jet

Only compactness of the limiting image and first-derivative continuity
of the outer operation are used. In particular no uniform second
derivative of an approximating jet is required.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology

namespace Vacuum.Band

variable {ι B E V : Type*} [PseudoMetricSpace B] [NormedAddCommGroup E]
  [NormedAddCommGroup V]

structure Modulus (l : Filter ι) (S : Set B) (σ : ℝ)
    (G : ι → B → E) (g : B → E) : Prop where
  compact : IsCompact S
  continuous : ContinuousOn g S
  approx : ∀ᶠ i in l, ContinuousOn (G i) S
  uniform : TendstoUniformlyOn G g l S
  common : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ LocalPower S C r σ g ∧
    ∀ᶠ i in l, LocalPower S C r σ (G i)

variable {l : Filter ι} {S : Set B} {σ β : ℝ} {g : B → E} {G : ι → B → E}
  {f : B → V} {F : ι → B → V}

theorem range_bound (hs : IsCompact S) (hc : ContinuousOn g S)
    (hu : TendstoUniformlyOn G g l S) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ S, ‖g x‖ ≤ R) ∧ ∀ᶠ i in l, ∀ x ∈ S, ‖G i x‖ ≤ R := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨1+|M|, by positivity,fun x hx => by linarith [hM x hx,le_abs_self M], ?_⟩
  filter_upwards [tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with i hi x hx
  exact (norm_le_norm_sub_add _ (g x)).trans (add_le_add
    (by rw [← dist_eq_norm,dist_comm]; exact (hi x hx).le) ((hM x hx).trans (le_abs_self _)))

theorem Modulus.holder (h : Modulus l S σ G g) (hb : 0 < β) (hs : β < σ) :
    StrongHolder l S β G g := by
  obtain ⟨_,_,hc,hr,hg,hG⟩ := h.common
  exact interpolate hr hc hb hs hg hG h.uniform

omit [PseudoMetricSpace B] in
theorem uniform_pair (h : TendstoUniformlyOn G g l S) (k : TendstoUniformlyOn F f l S) :
    TendstoUniformlyOn (fun i z => (G i z,F i z)) (fun z => (g z,f z)) l S := by
  refine tendstoUniformlyOn_iff.mpr (fun ε he => ?_)
  filter_upwards [tendstoUniformlyOn_iff.mp h ε he,tendstoUniformlyOn_iff.mp k ε he]
    with i hi ki z hz
  exact max_lt (hi z hz) (ki z hz)

theorem Modulus.pair (h : Modulus l S σ G g) (k : Modulus l S σ F f) :
    Modulus l S σ (fun i z => (G i z,F i z)) (fun z => (g z,f z)) := by
  obtain ⟨A,r,ha,hr,hg,hG⟩ := h.common
  obtain ⟨C,s,hc,hs,hf,hF⟩ := k.common
  have step {u : B → E} {v : B → V} (hu : LocalPower S A r σ u)
      (hv : LocalPower S C s σ v) :
      LocalPower S (max A C) (min r s) σ (fun z => (u z,v z)) := by
    intro x hx y hy hxy
    rw [Prod.dist_eq,max_mul_of_nonneg _ _ (Real.rpow_nonneg dist_nonneg _)]
    exact max_le_max (hu _ hx _ hy (le_min_iff.mp hxy).1)
      (hv _ hx _ hy (le_min_iff.mp hxy).2)
  exact ⟨h.compact,h.continuous.prodMk k.continuous,
    (h.approx.and k.approx).mono (fun _ hi => hi.1.prodMk hi.2),
    uniform_pair h.uniform k.uniform,_,_,by positivity,by positivity,step hg hf,
    (hG.and hF).mono fun _ hi => step hi.1 hi.2⟩


theorem Modulus.post [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ V]
    (h : Modulus l S σ G g) {φ : E → V} (hφ : ContDiff ℝ 1 φ) :
    Modulus l S σ (fun i z => φ (G i z)) (fun z => φ (g z)) := by
  obtain ⟨R,_,hg,hG⟩ := range_bound h.compact h.continuous h.uniform
  obtain ⟨A,r,ha,hr,hg',hG'⟩ := h.common
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  have step {u : B → E} (hu : ∀ x ∈ S, ‖u x‖ ≤ R) (h' : LocalPower S A r σ u) :
      LocalPower S (|M| * A) r σ (fun z => φ (u z)) := by
    intro x hx y hy hxy
    have hb (z : B) (hz : z ∈ S) : u z ∈ closedBall (0 : E) R := by
      simpa only [mem_closedBall,dist_zero_right] using hu _ hz
    have hl := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ.differentiable (by simp) z)
      (fun z hz => (hM z hz).trans (le_abs_self M)) (hb y hy) (hb x hx)
    rw [← dist_eq_norm,← dist_eq_norm] at hl
    rw [mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left (h' x hx y hy hxy) (abs_nonneg _))
  exact ⟨h.compact,hφ.continuous.comp_continuousOn h.continuous,
    h.approx.mono (fun _ hi => hφ.continuous.comp_continuousOn hi),
    Geometry.compact_composition h.compact h.uniform h.continuous φ
      (fun _ _ => hφ.continuous.continuousAt),
    _,_,by positivity,hr,step hg hg',(hG.and hG').mono fun _ hi => step hi.1 hi.2⟩

theorem Modulus.identity [NormedSpace ℝ E] {D : Set E}
    (hs : IsCompact D) (hσ : σ ≤ 1) (hp : 0 < σ) :
    Modulus l D σ (fun _ => id) id := by
  have step : LocalPower D 1 1 σ id := by
    intro x _ y _ hxy
    rw [id,id,one_mul]
    rcases (show 0 ≤ dist x y from dist_nonneg).eq_or_lt with hd|hd
    · simp [← hd,Real.zero_rpow hp.ne']
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hxy hσ
  exact ⟨hs,continuousOn_id,Eventually.of_forall fun _ => continuousOn_id,
    tendstoUniformlyOn_iff.mpr (fun _ he => Eventually.of_forall fun _ _ _ => by simpa),
    1,1,zero_le_one,zero_lt_one,step,Eventually.of_forall fun _ => step⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E]
  {K : Set X} {A L : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {U : ℝ × X → E} {J : ι → ℝ × X → E}

theorem GraphLimit.modulus (h : GraphLimit l K A L σ d c J U) :
    Modulus l (cylinder K) σ J U := by
  have hl := h.ref.lip
  have hs := h.ref.pos
  have ha := h.ref.nonneg
  exact ⟨isCompact_Icc.prod h.compact,h.ref.cont,h.app.mono (fun _ hi => hi.cont),
    h.uniform,_,_,by unfold PowerBound.modulus; positivity,by positivity,
    h.ref.localPower,h.app.mono fun _ hi => hi.localPower⟩

end Vacuum.Band
