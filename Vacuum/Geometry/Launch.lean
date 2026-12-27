module

public import Vacuum.Geometry.OpticalEquations
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith

/-!
Null launch from a marked vertex. The sphere is represented by an arbitrary
local angular chart in the observer's normalized sky. No symmetry, no
nonfocusing bound and no optical ODE are assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

abbrev Label := Fin 2 → ℝ
abbrev Pars := ℝ × Label

def radial : Pars := (1,0)
def angular (b : Label) : Pars := (0,b)
def ray (y : Label) (t : ℝ) : Pars := (t,y)
def slice (t : ℝ) (y : Label) : Pars := (t,y)

theorem ray_deriv (y : Label) (t : ℝ) : HasDerivAt (ray y) radial t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)

theorem slice_diff (t : ℝ) (y : Label) : DifferentiableAt ℝ (slice t) y :=
  ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)).differentiableAt

theorem D_slice (t : ℝ) (b y : Label) : D b (slice t) y = angular b := by
  exact DFunLike.congr_fun ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) y)).fderiv b

/-- Scalar propagation including the launch endpoint. -/
theorem stays_zero {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn f (Icc 0 s)) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt f 0 t) : f s = 0 := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hs hcont hd
  rw [h0, sub_zero, sub_zero] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right hs.ne'

/-- Nonzero parallel data cannot come to rest, even with a varying matrix
coefficient. The endpoint derivative at the vertex is not used. -/
theorem parallel_ne_zero {A : ℝ → Vec →L[ℝ] Vec} {K : ℝ → Vec} {s : ℝ}
    (hs : 0 < s) (hc : ContinuousOn K (Icc 0 s)) (ha : ContinuousOn A (Icc 0 s))
    (hd : ∀ t ∈ Ioc 0 s, HasDerivAt K (-(A t (K t))) t) (h0 : K 0 ≠ 0) :
    K s ≠ 0 := by
  intro hz
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let rev := fun t : ℝ => s - t
  have hmap : MapsTo rev (Icc 0 s) (Icc 0 s) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hrev : ContinuousOn (K ∘ rev) (Icc 0 s) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn hmap
  have dd (t : ℝ) (ht : t ∈ Ico 0 s) :
      HasDerivWithinAt (K ∘ rev) (A (rev t) (K (rev t))) (Ici t) t := by
    have e : rev t ∈ Ioc 0 s := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
    have h := (hd (rev t) e).scomp t ((hasDerivAt_id' t).const_sub s)
    simp only [neg_smul, one_smul, neg_neg] at h
    exact h.hasDerivWithinAt
  have hu := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := C) hrev dd (by simpa [rev] using hz)
    (fun t ht => (A (rev t)).le_opNorm (K (rev t)) |>.trans
       (mul_le_mul_of_nonneg_right (hC (rev t) (hmap (Ico_subset_Icc_self ht))) (norm_nonneg _)))
    s (right_mem_Icc.mpr hs.le)
  exact h0 (by simpa [rev] using hu)

/-- A chart of rays launched at one point. The map σ has a local C³
extension at time zero. The affine equation is required only for t > 0.
The sky gives the initial velocities in a single unit tetrad. -/
structure Launch (M : Lorentz) where
  T : ℝ
  duration : 0 < T
  U : Set Label
  open_labels : IsOpen U
  o : Vec
  E : Vec ≃L[ℝ] Vec
  ortho : ∀ u v, M.g o (E u) (E v) = minkowski u v
  sky : Label → Vec
  time : ∀ y ∈ U, sky y 0 = 1
  light : ∀ y ∈ U, minkowski (sky y) (sky y) = 0
  σ : Pars → Vec
  point : ∀ y ∈ U, σ (0,y) = o
  velocity : ∀ y ∈ U, D radial σ (0,y) = E (sky y)
  inside : ∀ t ∈ Ico 0 T, ∀ y ∈ U, σ (t,y) ∈ M.domain
  regular : ∀ t ∈ Ico 0 T, ∀ y ∈ U, ContDiffAt ℝ 3 σ (t,y)
  affine : ∀ t ∈ Ioo 0 T, ∀ y ∈ U, M.cov σ radial (D radial σ) (t,y) = 0

namespace Launch

variable {M : Lorentz} (C : Launch M) {t : ℝ} {y : Label}

/-- Local sky basis q-orthonormal at the chosen direction. -/
def UnitBasis (y : Label) (a : Fin 2 → Label) : Prop :=
  ∀ i j, minkowski (D (a i) C.sky y) (D (a j) C.sky y) = (1 : Screen) i j

def K (p : Pars) : Vec := D radial C.σ p
def J (b : Label) (p : Pars) : Vec := D (angular b) C.σ p
def metric (a : Fin 2 → Label) (y : Label) : ℝ → Screen :=
  M.cut C.σ (angular ∘ a) ∘ ray y

theorem aff (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) :
    M.AffineAt C.σ radial (t,y) := by
  have h := Ioo_subset_Ico_self ht
  refine ⟨C.inside t h y hy, C.regular t h y hy, ?_⟩
  filter_upwards [(isOpen_Ioo.prod C.open_labels).eventually_mem
    (Set.mk_mem_prod ht hy)] with p hp
  exact C.affine p.1 hp.1 p.2 hp.2

theorem diff (ht : t ∈ Ico 0 C.T) (hy : y ∈ C.U) : DifferentiableAt ℝ C.σ (t,y) :=
  (C.regular t ht y hy).differentiableAt (by norm_num)

theorem D_diff (ht : t ∈ Ico 0 C.T) (hy : y ∈ C.U) (b : Pars) :
    DifferentiableAt ℝ (D b C.σ) (t,y) :=
  Geometry.D_diff b ((C.regular t ht y hy).of_le (by norm_num))

theorem J_zero (hy : y ∈ C.U) (b : Label) : C.J b (0,y) = 0 := by
  have he : C.σ ∘ slice 0 =ᶠ[𝓝 y] fun _ => C.o :=
    (C.open_labels.eventually_mem hy).mono fun _ hu => C.point _ hu
  have h := D_congr he b
  rw [D_comp (f := slice 0) b (C.diff (left_mem_Ico.mpr C.duration) hy) (slice_diff 0 y),
    D_slice, D_const] at h
  exact h

theorem K_zero_ne (hy : y ∈ C.U) : C.K (0,y) ≠ 0 := by
  unfold K
  rw [C.velocity y hy]
  intro hz
  have h : C.sky y = 0 := C.E.injective (hz.trans (map_zero C.E).symm)
  have hu := C.time y hy
  simp [h] at hu

theorem K_ne (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) : C.K (t,y) ≠ 0 := by
  let f := C.K ∘ ray y
  let A := fun s => M.Γ (C.σ (s,y)) (C.K (s,y))
  have sub : Icc 0 t ⊆ Ico 0 C.T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hc : ContinuousOn f (Icc 0 t) := by
    intro s hs
    exact ((C.D_diff (sub hs) hy radial).continuousAt.comp (f := ray y) (x := s)
      (ray_deriv y s).continuousAt).continuousWithinAt
  have ha : ContinuousOn A (Icc 0 t) := by
    intro s hs
    have hΓ := M.Γ_diff (C.inside s (sub hs) y hy)
    have hA := ((hΓ.comp (s,y) (C.diff (sub hs) hy)).clm_apply
      (C.D_diff (sub hs) hy radial)).continuousAt
    exact (hA.comp (f := ray y) (x := s) (ray_deriv y s).continuousAt).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioc 0 t) : HasDerivAt f (-(A s (f s))) s := by
    have ht' : s ∈ Ioo 0 C.T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have h := C.affine s ht' y hy
    unfold Lorentz.cov at h
    have e : D radial (D radial C.σ) (s,y) = -(A s (f s)) := eq_neg_of_add_eq_zero_left h
    rw [← e]
    exact (C.D_diff (sub (Ioc_subset_Icc_self hs)) hy radial).hasFDerivAt.comp_hasDerivAt
      (f := ray y) s (ray_deriv y s)
  exact parallel_ne_zero ht.1 hc ha hd (C.K_zero_ne hy)

theorem pair_diff (ht : t ∈ Ico 0 C.T) (hy : y ∈ C.U) (v w : Pars) :
    DifferentiableAt ℝ (M.pair C.σ (D v C.σ) (D w C.σ)) (t,y) :=
  M.pair_diff (C.inside t ht y hy) (C.diff ht hy) (C.D_diff ht hy v) (C.D_diff ht hy w)

theorem pair_on_ray (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) (v w : Pars) :
    ContinuousOn (M.pair C.σ (D v C.σ) (D w C.σ) ∘ ray y) (Icc 0 t) := by
  intro s hs
  have h := C.pair_diff (t := s) ⟨hs.1,hs.2.trans_lt ht.2⟩ hy v w
  exact (h.continuousAt.comp (f := ray y) (x := s)
    (ray_deriv y s).continuousAt).continuousWithinAt

/-- The emerging generators stay null, by metric compatibility. -/
theorem null (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) :
    M.pair C.σ (D radial C.σ) (D radial C.σ) (t,y) = 0 := by
  apply stays_zero ht.1 (C.pair_on_ray ht hy radial radial)
  · unfold Function.comp ray Lorentz.pair
    rw [C.point y hy, C.velocity y hy, C.ortho, C.light y hy]
  intro s hs
  have hs' : s ∈ Ioo 0 C.T := ⟨hs.1,hs.2.trans ht.2⟩
  have h := C.aff hs' hy
  have hpair := M.D_pair h.inside h.diff (h.D_diff radial) (h.D_diff radial) radial
  simp only [Lorentz.pair, h.zero, map_zero, zero_apply, add_zero] at hpair
  rw [← hpair]
  exact (C.pair_diff (Ioo_subset_Ico_self hs') hy radial radial).hasFDerivAt.comp_hasDerivAt
    (f := ray y) s (ray_deriv y s)

theorem null_near (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) :
    M.pair C.σ (D radial C.σ) (D radial C.σ) =ᶠ[𝓝 (t,y)] fun _ => 0 :=
  ((isOpen_Ioo.prod C.open_labels).eventually_mem (Set.mk_mem_prod ht hy)).mono
    fun _ hp => C.null hp.1 hp.2

theorem dK_orth (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) (v : Pars) :
    M.g (C.σ (t,y)) (M.cov C.σ v (D radial C.σ) (t,y)) (D radial C.σ (t,y)) = 0 := by
  have h := C.aff ht hy
  have e := M.D_pair h.inside h.diff (h.D_diff radial) (h.D_diff radial) v
  rw [D_congr (C.null_near ht hy) v, D_const] at e
  unfold Lorentz.pair at e
  rw [M.g_symm h.inside (D radial C.σ (t,y))] at e
  linarith

/-- The null Gauss lemma in commuting generator labels, including
nonorthonormal angular coordinates. -/
theorem normal (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) (b : Label) :
    M.pair C.σ (D (angular b) C.σ) (D radial C.σ) (t,y) = 0 := by
  apply stays_zero ht.1 (C.pair_on_ray ht hy (angular b) radial)
  · change M.g _ (C.J b (0,y)) _ = 0
    rw [C.J_zero hy b, map_zero, zero_apply]
  intro s hs
  have hs' : s ∈ Ioo 0 C.T := ⟨hs.1,hs.2.trans ht.2⟩
  have h := C.aff hs' hy
  have e := M.D_pair h.inside h.diff (h.D_diff (angular b)) (h.D_diff radial) radial
  unfold Lorentz.pair at e
  rw [h.zero, map_zero, add_zero, M.cov_torsion h.inside h.c2,
    C.dK_orth hs' hy] at e
  rw [← e]
  exact (C.pair_diff (Ioo_subset_Ico_self hs') hy (angular b) radial).hasFDerivAt.comp_hasDerivAt
    (f := ray y) s (ray_deriv y s)

theorem normal_near (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) (a : Fin 2 → Label) :
    M.NormalAt C.σ radial (angular ∘ a) (t,y) :=
  fun i => ((isOpen_Ioo.prod C.open_labels).eventually_mem (Set.mk_mem_prod ht hy)).mono
    fun _ hp => C.normal hp.1 hp.2 (a i)

theorem metric_diff (ht : t ∈ Ico 0 C.T) (hy : y ∈ C.U) (a : Fin 2 → Label) :
    HasScreenDerivAt (C.metric a y) (sdiff (C.metric a y) t) t :=
  fun i j => ((C.pair_diff ht hy (angular (a i)) (angular (a j))).comp
    (f := ray y) t (ray_deriv y t).differentiableAt).hasDerivAt

theorem cut_at (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) {a : Fin 2 → Label}
    (hp : 0 < (C.metric a y t).det) :
    M.CutAt C.σ radial (angular ∘ a) (ray y t) :=
  ⟨C.aff ht hy, C.normal_near ht hy a, C.K_ne ht hy, C.null ht hy, hp⟩

theorem cut_near (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U) {a : Fin 2 → Label}
    (hp : 0 < (C.metric a y t).det) :
    ∀ᶠ s in 𝓝 t, M.CutAt C.σ radial (angular ∘ a) (ray y s) := by
  have hc := (C.metric_diff (Ioo_subset_Ico_self ht) hy a).det.continuousAt
  filter_upwards [isOpen_Ioo.eventually_mem ht,continuousAt_const.eventually_lt hc hp]
    with s hs hs'
  exact C.cut_at hs hy hs'

/-- The regular positive-radius optical equations at every nondegenerate
cut in the vertex parameterization. -/
theorem optical_equations (hv : M.IsVacuum) (ht : t ∈ Ioo 0 C.T) (hy : y ∈ C.U)
    {a : Fin 2 → Label} (hp : 0 < (C.metric a y t).det) :
    let γ := C.metric a y
    let φ := area ∘ γ
    let S := cutShear γ
    HasDerivAt (deriv φ) (-(1/2 : ℝ) * (S t * S t).trace * φ t) t ∧
      markedCurvature γ t = tidal (γ t) (M.extreme C.σ radial (angular ∘ a) (t,y)) :=
  (M.vacuum_optics hv (Eventually.of_forall (ray_deriv y))
    (C.cut_near ht hy hp)).2.2.2.2

end Launch
end Vacuum.Geometry
