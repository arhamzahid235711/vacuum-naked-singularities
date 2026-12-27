module

public import Vacuum.Analysis.ConormalDrift

/-!
# Signed extreme-curvature bound on a smooth vacuum repair

The angular shape and the positive twist are fixed. We choose the
accuracy, then the ratio of launch radii, then a constant for all
repair scales, on both punctured sides. The hypotheses are local shell
bounds and first-jet closeness on the late strip. Producing the shells
from the initial data is a separate problem.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real

namespace Vacuum.Extreme
open Commutator Axial Damping

variable {Z : ℝ → Chart} {X A B : Chart → Chart} {f : Chart → Fields}
    {R : Chart → ℝ} {W₀ : Chart → ℂ} {n : ℕ} {a b H ε : ℝ}

theorem Shell.clock (h : Shell n Z X A B R W₀ f a b H) (ha : (Z a).1 = a) :
    ∀ t ∈ Icc a b, (Z t).1 = t := by
  let g := fun t => (Z t).1 - t
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt g 0 t := by
    have hz := (ContinuousLinearMap.fst ℝ ℝ Cylinder).hasFDerivAt.comp_hasDerivAt _ (h.path t ht)
    change HasDerivAt (fun r => (Z r).1) (X (Z t)).1 t at hz
    rw [(h.geometry t ht).self_of_nhds.2.1] at hz
    simpa using hz.fun_sub (hasDerivAt_id' t)
  intro t ht
  obtain heq|hlt := h.duration.eq_or_lt
  · have e : t = a := by linarith [ht.1,ht.2]
    rwa [e]
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
  have eq := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (f := g) (𝕜 := ℝ)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [fderivWithin_eq_fderiv (hu _ hx) (hd x hx).differentiableAt, (hd x hx).hasFDerivAt.fderiv]; simp)
    ht (left_mem_Icc.mpr h.duration)
  simpa [g,ha,sub_eq_zero] using eq

def amplitude (n : ℕ) (C k H S : ℝ) :=
  let E := firstBound S (budget n H) n
  1 + 2^n * max E (majorant C k (max (budget n H) E) n)

theorem amplitude_pos (n : ℕ) (hH : 0 ≤ H) (C k S : ℝ) :
    0 < amplitude n C k H S := by
  have he := first_nonneg S (budget_pos n hH) n
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact mul_nonneg (by positivity) (le_max_of_le_left he)

variable {K L r d mid μ Λ T C ν V : ℝ} {J : ℝ → Jet}

theorem Shell.bound (h : Shell n Z X A B R W₀ f a b H)
    (hn : 1 ≤ n) (hV : 0 < V) (he : 0 < ε) (hε : ε^2 ≤ 1/4)
    (hd : 0 < d) (hgap : (n:ℝ)*(4*d) < ε^2/8) (hm : |mid| < 1)
    (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ)
    (profile : ∀ x ∈ Icc (-1:ℝ) 1, Admissible (J x) d μ Λ mid x)
    (hc : Constants n V μ Λ d (ε^2/8) T C ν)
    (hX : ∀ s ∈ Icc a b, JetBound 1 X (Z s) V)
    (hr : 0 < r) (hL : 0 < L) (hK : L ≤ K) (ha : (Z a).1 = a)
    (hstart : L*r ≤ vScale (Z a))
    (compare : ∀ s ∈ Icc a b, K*r ≤ vScale (Z s) →
        Transfer ε (R (Z s)) (vScale (Z s)) (f (Z s)) ∧
          Near X (Z s) J (min (tolerance μ Λ d) ν)) :
    ∀ s ∈ Icc a b, JetBound n (scaled W₀) (Z s)
      (amplitude n C (ε^2/8) H (log (K/L)) * power (-1+ε^2/64) (Z s)) := by
  have hk := hL.trans_le hK
  let t := max a (log (K*r))
  have hta : a ≤ t := le_max_left ..
  have ht : t-a ≤ log (K/L) := by
    rw [vScale,ha,← log_le_iff_le_exp (by positivity)] at hstart
    rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (log_nonneg ((one_le_div hL).mpr hK)))
      (sub_le_iff_le_add.mp (launch_duration hr hk hL hstart le_rfl))
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc hta le_rfl
  have cmp (s : ℝ) (hs : s ∈ Icc t b) :=
    compare s (sub hs) (by
      rw [vScale,h.clock ha s (sub hs),← log_le_iff_le_exp (by positivity)]
      exact (le_max_right ..).trans hs.1)
  have hσ : ε^2/64 ∈ Icc (0:ℝ) (2/3) := ⟨by positivity,by linarith⟩
  have input := h.inputs hσ
  have band := near_band (le_refl 1) (fun s hs => h.path s (sub hs))
    (fun s hs => hX s (sub hs))
    (fun s hs => (h.geometry s (sub hs)).mono fun _ hy => hy.2.1)
    (fun s hs => (cmp s hs).2)
  have late : Late (angular ∘ Z) (angular ∘ X ∘ Z)
      (fun s => spatial (fderiv ℝ X (Z s))) (fun s => fderiv ℝ X (Z s))
      (J ∘ height ∘ angular ∘ Z) t b V μ Λ mid d ν := by
    refine ⟨band.1,band.2,fun s hs => profile _ ?_⟩
    exact abs_le.mp (projected (band.1.unit s hs) 0).range.1
  have damp (s : ℝ) (hs : s ∈ Icc t b) :
      (mainCoeff (ε^2/64) f R (Z s)).re ≤ -(ε^2/8) := by
    obtain ⟨I,q,D,κ,hI,hr',hh,ht'⟩ := (cmp s hs).1
    rw [mainCoeff,real_coeff]
    exact (hI.transfer hr' hh ht').2.2
  have hb := input.stitch hn (budget_pos n h.positive) hta ht damp late hc hμ hΛ hm.le hd hV hgap
  intro s hs
  have hu := ((input.row s hs).field.of_le
    (show (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ _))
  refine (remove_weight (σ := ε^2/64) (by rw [abs_le]; constructor <;> linarith [hσ.1,hσ.2])
    ⟨hu,hb s hs⟩).mono ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

/-- Uniform signed estimate. The tolerance is chosen before the size
of the possibly undamped launch segment, which in turn is chosen before
the repair radius and the trajectory. The conclusion controls all mixed
derivatives through n, including those transverse to the trajectory.
Only the velocity bound V must be fixed before choosing the tolerance.
The initial jet bound can depend on the resulting width of the strip. -/
theorem signed_strip (hn : 1 ≤ n) (hV : 0 < V) (he : 0 < ε) (hε : ε^2 ≤ 1/4)
    (hd : 0 < d) (hgap : (n:ℝ)*(4*d) < ε^2/8) (hm : |mid| < 1)
    (hp : ContinuousOn (fun x => (J x).p) (Icc (-1) 1))
    (hp' : ContinuousOn (fun x => (J x).dp) (Icc (-1) 1))
    (hh' : ContinuousOn (fun x => (J x).dh) (Icc (-1) 1))
    (hs : ∀ x ∈ Icc (-1:ℝ) 1, Shape (J x) d mid x) :
    ∃ η : ℝ, 0 < η ∧ ∀ L K H : ℝ, 0 < L → L ≤ K → 0 ≤ H →
      ∃ M : ℝ, 0 < M ∧ ∀ (r a b : ℝ) (Z : ℝ → Chart) (X A B : Chart → Chart)
        (R : Chart → ℝ) (W₀ : Chart → ℂ) (f : Chart → Fields),
        0 < r → (Z a).1 = a → L*r ≤ vScale (Z a) →
        Shell n Z X A B R W₀ f a b H → (∀ s ∈ Icc a b, JetBound 1 X (Z s) V) →
        (∀ s ∈ Icc a b, K*r ≤ vScale (Z s) →
          Transfer ε (R (Z s)) (vScale (Z s)) (f (Z s)) ∧ Near X (Z s) J η) →
        ∀ s ∈ Icc a b, JetBound n (scaled W₀) (Z s)
          (M * exp (Z s).2.1 ^ (-1+ε^2/64)) := by
  obtain ⟨μ,Λ,hμ,hΛ,hJ⟩ := choose_metric (P := J) isCompact_Icc hd
    continuousOn_id continuousOn_const hp hp' hh' hs
  obtain ⟨T,C,ν,hc⟩ := choose_constants hμ hΛ hd hV hgap
  refine ⟨min (tolerance μ Λ d) ν,lt_min (tolerance_pos hμ hΛ hd) hc.time_pos,?_⟩
  intro L K H hL hK hH
  refine ⟨_, amplitude_pos n hH C (ε^2/8) (log (K/L)), ?_⟩
  intro r a b Z X A B R W₀ f hr ha hstart h hX cmp s ht
  rw [rpow_def_of_pos (exp_pos _),log_exp]
  exact h.bound hn hV he hε hd hgap hm hμ hΛ hJ hc hX hr hL hK ha hstart cmp s ht

end Vacuum.Extreme
