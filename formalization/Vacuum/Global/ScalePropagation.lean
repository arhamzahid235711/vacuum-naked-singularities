module

public import Vacuum.Global.ChartRetention
public import Vacuum.Global.CentreJet
public import Vacuum.Global.HomotheticJet

/-!
# Propagation in a fixed coordinate ball (MS-R2)

A target ball and a convex source patch are fixed independently of
the scale. From one point with controlled normalized differential,
each small homothetic map stays in the chart on the entire patch.
No continuity with respect to the scale parameter is required.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

variable {Y : Type*} [TopologicalSpace Y]

structure ScalingPatch (A D : CoordinateData) (e : OpenPartialHomeomorph Y R4)
    (S : Set R4) (q : R4) (R d M : ℝ) : Prop where
  shape : Convex ℝ S
  size : 0 ≤ d
  diam : ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ d
  radius : 0 < R
  chart : closedBall q R ⊆ e.target
  bound : 0 ≤ M
  source : ∀ x ∈ S, ‖A.Γ x‖ ≤ M
  target : ∀ x ∈ closedBall q R, ‖D.Γ x‖ ≤ M
  short : 6 * M * d < 1/2

structure ScaleMap (A D : CoordinateData) (e : OpenPartialHomeomorph Y R4)
    (S : Set R4) (F : R4 → Y) (t : ℝ) : Prop where
  cont : ∀ x ∈ S, ContinuousAt F x
  jet : ∀ x ∈ S, F x ∈ e.source → IsometryJet (A.scaled t) D (e ∘ F) x

/-- Convergence to a chart point together with smallness of the
cubic power of the normalized derivative multiplied by the scale. -/
structure ScaleLimit (e : OpenPartialHomeomorph Y R4) (q : R4)
    (F : ℝ → R4 → Y) (x : R4) : Prop where
  defined : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t x ∈ e.source
  point : Tendsto (fun t => e (F t x)) (𝓝[>] (0 : ℝ)) (𝓝 q)
  matrix : SmallScale (fun t => ‖scaledJet t (e ∘ F t) x‖)

namespace ScalingPatch
variable {A D : CoordinateData} {e : OpenPartialHomeomorph Y R4}
  {S : Set R4} {x y q : R4} {R d M : ℝ} (P : ScalingPatch A D e S q R d M)

include P

theorem chord {F : R4 → Y} {t L : ℝ} (H : ScaleMap A D e S F t)
    (hx : x ∈ S) (hy : y ∈ S) (ht : 0 < t) (hL : 0 < L) (hshort : t * L ≤ 1) :
    let p := fun s : ℝ => x + s • (y - x)
    ChartPair e (F ∘ p) (scaledJet t (e ∘ F) ∘ p) q R (2 * L)
      (2 * (t * L) * d) (6 * M * L * d) := by
  intro p
  have path (s : ℝ) : HasDerivAt p (y-x) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y-x)).const_add x
  have inside (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p s ∈ S :=
    P.shape.add_smul_sub_mem hx hy hs
  refine ⟨P.chart,fun s hs => (H.cont _ (inside s hs)).comp (path s).continuousAt,?_,?_⟩
  · intro s hs hz
    exact (H.jet _ (inside s hs) hz).scaled_derivative.continuousAt.comp (path s).continuousAt
  intro s hs hz hr hj
  have h := H.jet _ (inside s hs) hz
  have hd := P.diam _ hx _ hy
  have hJ : ‖scaledJet t (e ∘ F) (p s)‖ ≤ 2 * L := hj
  have hM := P.bound
  constructor
  · refine ⟨_,h.deriv.comp_hasDerivAt (f := p) s (path s),?_⟩
    rw [jet_eval ht,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left (((scaledJet t (e ∘ F) (p s)).le_opNorm _).trans
      (mul_le_mul hJ hd (norm_nonneg _) (by positivity))) ht.le).trans (le_of_eq (by ring))
  refine ⟨_,h.scaled_derivative.comp_hasDerivAt (f := p) s (path s),?_⟩
  have hdJ := h.scaled_bound ht hM hL hshort (P.source _ (inside s hs))
    (P.target _ (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hr))) hJ
  exact ((fderiv ℝ (scaledJet t (e ∘ F)) (p s)).le_opNorm _).trans
    (mul_le_mul hdJ hd (norm_nonneg _) (by positivity))

variable [T2Space Y]

theorem propagate {F : R4 → Y} {t L : ℝ} (H : ScaleMap A D e S F t)
    (hx : x ∈ S) (ht : 0 < t) (hL : 0 < L) (hshort : t * L ≤ 1)
    (he : F x ∈ e.source) (hr : ‖e (F x) - q‖ + 2 * (t * L) * d < R)
    (hJ : ‖scaledJet t (e ∘ F) x‖ ≤ L) :
    ∀ y ∈ S, F y ∈ e.source ∧ ‖e (F y) - q‖ < R ∧
      ‖scaledJet t (e ∘ F) y‖ < 2 * L ∧ ‖e (F y) - e (F x)‖ ≤ 2 * (t * L) * d := by
  intro y hy
  have hd := P.size
  have hM := P.bound
  have hB : ‖scaledJet t (e ∘ F) x‖ + 6 * M * L * d < 2 * L := by
    linarith only [hJ,mul_lt_mul_of_pos_right P.short hL,hL]
  have h := P.chord H hx hy ht hL hshort
  simpa only [Function.comp_apply,one_smul,zero_smul,add_zero,add_sub_cancel] using
    h.retain (by positivity) (by positivity)
      (by simpa using he) (by simpa using hr) (by simpa using hB)


variable {F : ℝ → R4 → Y}

theorem uniform (H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ScaleMap A D e S (F t) t)
    (hx : x ∈ S) (h : ScaleLimit e q F x) :
    let L := fun t => 1 + ‖scaledJet t (e ∘ F t) x‖
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ S, F t y ∈ e.source ∧ ‖e (F t y) - q‖ < R ∧
      ‖scaledJet t (e ∘ F t) y‖ < 2 * L t ∧ ‖e (F t y) - e (F t x)‖ ≤ 2 * (t * L t) * d := by
  intro L
  have hsmall : SmallScale L := h.matrix.one_add (Eventually.of_forall fun _ => norm_nonneg _)
  have hlin := hsmall.linear (Eventually.of_forall (by intro t; dsimp [L]; simp))
  have hpos : Tendsto (fun t => ‖e (F t x) - q‖ + 2 * (t * L t) * d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp h.point).add ((hlin.const_mul 2).mul_const d)
  filter_upwards [H,scale_pos,h.defined,hlin.eventually (eventually_lt_nhds zero_lt_one),
    hpos.eventually (eventually_lt_nhds P.radius)] with t hh ht he hl hp
  exact P.propagate hh hx ht (show 0 < L t by dsimp [L]; positivity) hl.le he hp
    (le_add_of_nonneg_left zero_le_one)

theorem spread (H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ScaleMap A D e S (F t) t)
    (hx : x ∈ S) (h : ScaleLimit e q F x) (hy : y ∈ S) : ScaleLimit e q F y := by
  let L := fun t => 1 + ‖scaledJet t (e ∘ F t) x‖
  have hsmall : SmallScale L := h.matrix.one_add (Eventually.of_forall fun _ => norm_nonneg _)
  have hlin := hsmall.linear (Eventually.of_forall (by intro t; dsimp [L]; simp))
  have hy' := (P.uniform H hx h).mono fun _ ht => ht y hy
  refine ⟨hy'.mono (fun _ ht => ht.1),?_,hsmall.of_bound (C := 2)
    (hy'.mono (fun _ ht => ⟨norm_nonneg _,ht.2.2.1.le⟩))⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t => 2 * (t * L t) * d + ‖e (F t x) - q‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) by
      simpa only [mul_zero,zero_mul,add_zero] using
        ((hlin.const_mul 2).mul_const d).add (tendsto_iff_norm_sub_tendsto_zero.mp h.point)))
  filter_upwards [hy'] with t ht
  exact (norm_sub_le_norm_sub_add_norm_sub (e (F t y)) (e (F t x)) q).trans
    (add_le_add_left ht.2.2.2 _)

end ScalingPatch
end Vacuum.Global
