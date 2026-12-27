module

public import Vacuum.Exterior.StationaryInverse
public import Vacuum.Exterior.ShearSource

/-!
The stationary shear and terminal value from the prescribed source
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

open Rotation

variable {A : Front} {κ : ℝ} (S : A.Push κ)

theorem inverse_sym (R : A.Regular κ) {f : Two} (hs : ∀ x, (f x).transpose = f x)
    {x : Label} (hi : IntegrableOn (fun t => S.apply f t x) (Ioi (0:ℝ))) :
    (S.inverse f x).transpose = S.inverse f x := by
  change Sheet.transpose (S.inverse f x) = S.inverse f x
  rw [Travel.inverse,map_neg,← Sheet.transpose.integral_comp_comm hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact transport_sym S R.slot hs (le_of_lt ht) x

theorem inverse_trace (R : A.Regular κ) {f : Two} (hf : ∀ x, tr A.g f x = 0)
    {x : Label} (hi : IntegrableOn (fun t => S.apply f t x) (Ioi (0:ℝ))) :
    tr A.g (S.inverse f) x = 0 := by
  let T := Sheet.tr.comp (ContinuousLinearMap.mul ℝ Screen (A.g x)⁻¹)
  have ht (G : Two) : T (G x) = tr A.g G x := by
    change Sheet.tr (_ * _) = _
    rw [Sheet.tr_apply,Sheet.contract_trace (R.positive _)]
    rfl
  rw [← ht,Travel.inverse,map_neg,← T.integral_comp_comm hi,neg_eq_zero]
  apply Eq.trans (b := ∫ _ in Ioi (0:ℝ), (0:ℝ)) _ (by simp)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact (ht _).trans (transport_trace S R hf (le_of_lt hu) x)


variable {β ε s z : ℝ} {J : ℝ → Axial.Jet} {n : ℕ}

theorem side_decay (R : A.Regular κ)
    (hn : 2 ≤ n) (hb : ContDiff ℝ (n+1:ℕ) A.b) (hl : ContDiff ℝ (n+1:ℕ) (A.spin κ))
    (he : 0 < ε) (hβ : 0 ≤ β) (hm : n * β < 1/100)
    (hp : Profile J (β*ε^2/4) z) (hs : s^2 = 1) (hJ : A.b = drift s J)
    (hd : ∀ y, A.σ κ y ≤ -(ε^2/5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Two, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → Travel.size n f (side z s) m → ∀ j ≤ n, ∀ t, 0 ≤ t →
      ∀ x ∈ side z s, ‖iteratedFDeriv ℝ j (S.apply f t) x‖ ≤ C*m * Real.exp (-(ε^2/8)*t) := by
  obtain ⟨B,_,hB⟩ := chart_growth (E := Screen) hp hs
  have hh : ContDiff ℝ (3:ℕ) A.b := hb.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  have h := hB _ _ S hh hJ
  rw [show 4*(β*ε^2/4) = β*ε^2 by ring] at h
  exact angular_decay S R (compact_side hp.middle hs) hb hl (invariant S hs hp hJ) he hβ hm hd h

/-- No equation or estimate for the input field A.h is used. The limit
is the stationary inverse. The same integral on a finite interval gives
the terminal solution with zero end value. The limiting equation here
is on the open side and the size and convergence bounds include its edge. -/
theorem construct_shear (R : A.Regular κ)
    (hn : 2 ≤ n) (hb : ContDiff ℝ (n+1:ℕ) A.b) (hl : ContDiff ℝ (n+1:ℕ) (A.spin κ))
    (hf : ContDiff ℝ n A.shearSource)
    (he : 0 < ε) (hβ : 0 ≤ β) (hm : n * β < 1/100)
    (hp : Profile J (β*ε^2/4) z) (hs : s^2 = 1) (hJ : A.b = drift s J)
    (hd : ∀ y, A.σ κ y ≤ -(ε^2/5)) :
    ∃ S : A.Push κ, let H := S.inverse A.shearSource
      ContDiffOn ℝ n H (interior (side z s)) ∧
      (∀ x ∈ side z s, (H x).transpose = H x ∧ tr A.g H x = 0) ∧
      (∀ x ∈ interior (side z s), A.transport H κ x = A.shearSource x) ∧
      (∀ t, 0 ≤ t → ∀ x ∈ side z s, H x - S.apply H t x = S.finite A.shearSource t x) ∧
      ∃ C ≥ (0:ℝ), ∀ t, 0 ≤ t → ∀ x ∈ side z s,
        ‖H x - S.finite A.shearSource t x‖ ≤ C * Real.exp (-(ε^2/8)*t) := by
  obtain ⟨K,hK⟩ := drift_lipschitz hs hp
  have hL := A.regular_operator hl
  obtain ⟨U⟩ := Travel.nonempty (L := A.operator κ) (b := A.b) (K := K) (by rwa [hJ])
    hL.continuous
  obtain ⟨C,hC,h⟩ := side_decay U R hn hb hl he hβ hm hp hs hJ hd
  obtain ⟨m,h₀,h₁⟩ := compact_size hf (compact_side hp.middle hs)
  have hj := h _ hf m h₀ h₁
  have hpos : 0 < ε^2/8 := by positivity
  obtain ⟨hi,hr,ha,hu⟩ := U.invert (by omega : 1 ≤ n) hb hL hf
    (invariant U hs hp hJ) hpos hj
  have hx := A.source_algebra R.positive R.metric
  have hh (y) (hy : y ∈ side z s) :=
    inverse_sym U R (fun z => (hx z).1) (hi y hy)
  refine ⟨U,hr,fun y hy => ⟨hh y hy,inverse_trace U R (fun z => (hx z).2) (hi y hy)⟩,
    ?_,hu,?_⟩
  · intro y hy
    have h₃ := (hr.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by
      simp only [ne_eq,Nat.cast_eq_zero];omega)
    rw [← A.generator_eq h₃ (hh y (interior_subset hy))]
    exact ha y hy

  refine ⟨C*m/(ε^2/8),by positivity,fun t ht x hy => ?_⟩
  rw [Travel.inverse,Travel.finite,← intervalIntegral.integral_Ioi_sub_Ioi (hi x hy) ht,
    neg_sub_neg,sub_right_comm, sub_self,zero_sub,norm_neg]
  have hcost := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hpos) t).const_mul (C*m)
  refine (norm_integral_le_of_norm_le hcost ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u htu
    simpa only [norm_iteratedFDeriv_zero] using hj 0 (Nat.zero_le _) u (ht.trans (le_of_lt htu)) x hy
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hpos)]
  ring

end Front
end Vacuum.Exterior
