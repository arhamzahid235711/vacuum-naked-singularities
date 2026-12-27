module

public import Vacuum.Flow.Linear

/-!
# The angular derivative is the solution of the variational equation

Work first with a single angular label. Grönwall gives a uniform
bound on its increments on the whole optical interval. The Taylor
remainder of the field and the initial differentiability then give
a small-o estimate, also uniform in optical time.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} {U : Set X} {S : Set E} {a b r ε : ℝ} {K L : ℝ≥0}
  {u v : ℝ → X → E} {f g : ℝ → E → E} {p q : X → E}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {P : X →L[ℝ] E} {V : ℝ → X →L[ℝ] E}

theorem Bunch.increments (h : Bunch a b U S f p u) (hab : a ≤ b)
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) S) (hx : x ∈ interior U)
    (hp : HasFDerivAt p P x) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b,
      ‖u t y - u t x‖ ≤ C * ‖y-x‖ := by
  obtain ⟨R,hR,hr⟩ := hp.isBigO_sub.exists_pos
  have hA := factor_pos K.coe_nonneg (sub_nonneg.mpr hab)
  refine ⟨factor K (b-a)*R,mul_pos hA hR,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hx,hr.bound] with y hy hb t ht
  have hnear := h.near hl hy (interior_subset hx) ht
  rw [dist_eq_norm,dist_eq_norm] at hnear
  rw [mul_assoc]
  exact hnear.trans (mul_le_mul_of_nonneg_left hb hA.le)

theorem Bunch.angular_error (h : Bunch a b U S f p u) (hab : a ≤ b)
    (hf : Field a b S f) (hc : IsCompact S) (hs : Convex ℝ S)
    (hx : x ∈ interior U) (hp : HasFDerivAt p P x)
    (h0 : V a = P) (hV : variation (fun t => D f t (u t x)) V a b)
    (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b, ‖u t y - u t x - V t (y-x)‖ ≤ ε * ‖y-x‖ := by
  obtain ⟨L,hl⟩ := hf.lip hc hs
  obtain ⟨C,hC,hc'⟩ := h.increments hab hl hx hp
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hf.dcont
  let K : ℝ≥0 := ⟨|M|,abs_nonneg _⟩
  have hx' := interior_subset hx
  have hb (t : ℝ) (ht : t ∈ Icc a b) : ‖D f t (u t x)‖ ≤ K :=
    (hM (t,u t x) ⟨ht,h.mem ht hx'⟩).trans (le_abs_self M)
  have hA := factor_pos K.coe_nonneg (sub_nonneg.mpr hab)
  have hh := div_pos he hA
  obtain ⟨δ,hδ,hd⟩ := hf.remainder hc hs (div_pos hh hC)
  have hai := (hasFDerivAt_iff_isLittleO.mp hp).def hh
  filter_upwards [mem_interior_iff_mem_nhds.mp hx,hc',hai,
    ball_mem_nhds x (div_pos hδ hC)] with y hy hr hi hyδ t ht
  have he' : 0 ≤ (ε / factor K (b-a)) * ‖y-x‖ := by positivity
  refine (remainder_estimate (h.solution x hx') (h.solution y hy) (hV.apply (y-x))
    hb he' ?_ ?_ t ht).trans_eq ?_
  · rw [h.initial _ hx',h.initial _ hy,h0]
    exact hi
  · intro s hs'
    have hm : dist (u s y) (u s x) < δ := by
      rw [mem_ball,dist_eq_norm,lt_div_iff₀' hC] at hyδ
      rw [dist_eq_norm]
      exact (hr s hs').trans_lt hyδ
    apply (hd _ hs' _ (h.mem hs' hx') _ (h.mem hs' hy) hm).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hC]
    exact (mul_le_mul_of_nonneg_left (hr _ hs') hh.le).trans_eq (by ring)
  · rw [← mul_assoc,mul_div_cancel₀ _ hA.ne']

theorem Bunch.differentiate [CompleteSpace E] (h : Bunch a b U S f p u) (hab : a ≤ b)
    (hf : Field a b S f) (hc : IsCompact S) (hs : Convex ℝ S)
    (hx : x ∈ interior U) (hp : HasFDerivAt p P x) :
    (∀ t ∈ Icc a b, DifferentiableAt ℝ (u t) x) ∧
    fderiv ℝ (u a) x = P ∧
    variation (fun t => D f t (u t x)) (fun t => fderiv ℝ (u t) x) a b := by
  let A := fun t => D f t (u t x)
  have hx' := interior_subset hx
  have ha : ContinuousOn A (Icc a b) := hf.dcont.comp
    (continuousOn_id.prodMk (h.solution x hx').cont) (fun _ ht => ⟨ht,h.mem ht hx'⟩)
  obtain ⟨V,h0,hV⟩ := variational hab ha P
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasFDerivAt (u t) (V t) x := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε he
    exact (h.angular_error hab hf hc hs hx hp h0 hV he).mono (fun _ hi => hi t ht)
  refine ⟨fun _ ht => (hd _ ht).differentiableAt,
    (hd a (left_mem_Icc.mpr hab)).fderiv.trans h0,?_⟩
  intro t ht
  dsimp only
  rw [(hd _ ht).fderiv]
  exact (hV t ht).congr_of_mem (fun _ hs => (hd _ hs).fderiv) ht

end Vacuum.Flow
