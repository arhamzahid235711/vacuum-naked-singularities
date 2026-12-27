module

public import Vacuum.Band.Vertical
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A uniform Hölder modulus on the product cylinder

A short angular segment at the original height can meet the singular graph
many times. Move the whole segment to a single nearby height. The derivative
cost on the new segment and the two vertical variations have the same
power of the separation. This works even at the endpoints of the cylinder.
-/

@[expose] public section
noncomputable section

open Set Metric

namespace Vacuum.Band

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev cylinder (K : Set X) := Icc (0 : ℝ) 1 ×ˢ K

/-- A power estimate on the classical derivative, and continuity of
the field itself across the cut. The constants are common to all rays. -/
structure PowerBound (K : Set X) (A L σ : ℝ) (c : X → ℝ) (F : ℝ × X → E) : Prop where
  convex : Convex ℝ K
  nonneg : 0 ≤ A
  lip : 0 ≤ L
  pos : 0 < σ
  subunit : σ ≤ 1
  graph : ∀ x ∈ K, ∀ y ∈ K, dist (c x) (c y) ≤ L * dist x y
  cont : ContinuousOn F (cylinder K)
  classical : ∀ z ∈ cylinder K, z.1 ≠ c z.2 → DifferentiableAt ℝ F z
  bound : ∀ z ∈ cylinder K, z.1 ≠ c z.2 →
    ‖fderiv ℝ F z‖ ≤ A * dist z.1 (c z.2) ^ (σ - 1)

namespace PowerBound

variable {K : Set X} {A L σ : ℝ} {c : X → ℝ} {F : ℝ × X → E}
  {x y : X} {u v : ℝ}

theorem along (h : PowerBound K A L σ c F)
    (hx : x ∈ K) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    dist (F (u,x)) (F (v,x)) ≤ 2 * (A / σ) * dist u v ^ σ := by
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      dist (F (b,x)) (F (a,x)) ≤ 2 * (A / σ) * dist b a ^ σ := by
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
    refine vertical (F := fun s => F (s,x)) (c := c x) hab h.nonneg h.pos h.subunit
      (h.cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨Icc_subset_Icc ha hb ht,hx⟩)) ?_
    intro t ht hne
    have hz : (t,x) ∈ cylinder K := ⟨⟨ha.trans ht.1.le,ht.2.le.trans hb⟩,hx⟩
    have ht' := ((h.classical _ hz hne).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    refine ⟨ht'.differentiableAt, ?_⟩
    change ‖deriv (F ∘ (fun z => (z,x))) t‖ ≤ _
    rw [ht'.deriv, ← Real.dist_eq]
    simpa [Prod.norm_def] using
      (fderiv ℝ F (t,x)).le_of_opNorm_le (h.bound _ hz hne) ((1 : ℝ),(0 : X))
  rcases le_total v u with huv | huv
  · exact step hv.1 hu.2 huv
  rw [dist_comm,dist_comm u]
  exact step hu.1 hv.2 huv


/-- On the translated segment the singular operator norm is bounded
by a single power of the distance between the two directions. -/
theorem across (h : PowerBound K A L σ c F)
    (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ Icc (0 : ℝ) 1)
    (hgap : (L + 1) * dist x y ≤ dist u (c x)) :
    dist (F (u,x)) (F (u,y)) ≤ A * dist x y ^ σ := by
  by_cases he : x = y
  · simp [he,Real.zero_rpow h.pos.ne']
  have hp := dist_pos.mpr he
  let D := {u} ×ˢ (K ∩ closedBall x (dist x y))
  have hD : Convex ℝ D :=
    (convex_singleton u).prod (h.convex.inter (convex_closedBall _ _))
  have sep (z : ℝ × X) (hz : z ∈ D) :
      z ∈ cylinder K ∧ dist x y ≤ dist z.1 (c z.2) := by
    have hu' : z.1 = u := hz.1
    have hg := (h.graph _ hz.2.1 x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2.2) h.lip)
    refine ⟨⟨hu' ▸ hu,hz.2.1⟩,?_⟩
    rw [hu']
    linarith [dist_triangle u (c z.2) (c x)]
  have hsub := hD.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => h.classical z (sep z hz).1 (dist_pos.mp (hp.trans_le (sep z hz).2)))
    (C := A * dist x y ^ (σ - 1)) (fun z hz =>
      (h.bound _ (sep z hz).1 (dist_pos.mp (hp.trans_le (sep z hz).2))).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hp (sep z hz).2 (sub_nonpos.mpr h.subunit)) h.nonneg))
    (show (u,y) ∈ D from ⟨rfl,hy,mem_closedBall.mpr (dist_comm y x).le⟩)
    (show (u,x) ∈ D from ⟨rfl,hx,mem_closedBall_self hp.le⟩)
  rw [← dist_eq_norm, ← dist_eq_norm,dist_prod_same_left,Real.rpow_sub_one hp.ne',
      mul_assoc,div_mul_cancel₀ _ hp.ne'] at hsub
  exact hsub

/-- Move a height a controlled distance to avoid any real cut. -/
theorem detour (hu : u ∈ Icc (0 : ℝ) 1) (b : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1/2) :
    ∃ v ∈ Icc (0 : ℝ) 1, r ≤ dist v b ∧ dist u v ≤ 2 * r := by
  by_cases h : r ≤ dist u b
  · exact ⟨u,hu,h,by rw [dist_self]; positivity⟩
  rw [Real.dist_eq] at h
  have hab := abs_lt.mp (lt_of_not_ge h)
  rcases le_total b (1/2) with hb|hb
  · refine ⟨b+r,⟨by linarith [hu.1],by linarith⟩,?_,?_⟩
    · rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hr]
    · rw [Real.dist_eq,abs_le]; constructor <;> linarith
  refine ⟨b-r,⟨by linarith,by linarith [hu.2]⟩,?_,?_⟩
  · rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr]
  · rw [Real.dist_eq,abs_le]; constructor <;> linarith

theorem horizontal (h : PowerBound K A L σ c F)
    (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : (L + 1) * dist x y ≤ 1/2) :
    dist (F (u,x)) (F (u,y)) ≤
      (4 * (A / σ) * (2 * (L + 1)) ^ σ + A) * dist x y ^ σ := by
  have hL := h.lip
  have hA := h.nonneg
  have hσ := h.pos
  obtain ⟨v,hv,hvg,hvu⟩ := detour hu (c x)
    (mul_nonneg (by positivity) dist_nonneg) hs
  have avg := add_le_add
    (add_le_add (h.along hx hu hv) (h.along hy hu hv)) (h.across hx hy hv hvg)
  apply (dist_triangle4_right _ _ _ _).trans (avg.trans _)
  rw [← mul_assoc] at hvu
  have hv' := Real.rpow_le_rpow dist_nonneg hvu hσ.le
  rw [Real.mul_rpow (by positivity) dist_nonneg] at hv'
  linarith [mul_le_mul_of_nonneg_left hv' (show 0 ≤ A / σ by positivity)]

def modulus (A L σ : ℝ) :=
  2 * (A / σ) + (4 * (A / σ) * (2 * (L + 1)) ^ σ + A)

theorem joint (h : PowerBound K A L σ c F)
    {z w : ℝ × X} (hz : z ∈ cylinder K) (hw : w ∈ cylinder K)
    (hs : (L + 1) * dist z w ≤ 1/2) :
    dist (F z) (F w) ≤ modulus A L σ * dist z w ^ σ := by
  obtain ⟨u,x⟩ := z
  obtain ⟨v,y⟩ := w
  have hL := h.lip
  have hA := h.nonneg
  have hσ := h.pos
  have hu : dist u v ≤ dist (u,x) (v,y) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hx : dist x y ≤ dist (u,x) (v,y) := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [modulus,add_mul]
  exact (dist_triangle _ (F (v,x)) _).trans (add_le_add
    ((h.along hz.2 hz.1 hw.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hu hσ.le) (by positivity)))
    ((h.horizontal hz.2 hw.2 hw.1
      ((mul_le_mul_of_nonneg_left hx (by positivity)).trans hs)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hx hσ.le) (by positivity))))

end PowerBound
end Vacuum.Band
